# 077 S3b — the `check` member (proposal 077 §9, question 8)

Status: drawn 2026-12-10 (WI-20261127-V69PS), against the code on 93213a999. S3 is built (its
record: `docs/design/077-s3-domains-by-head-and-typed-facts.md`). Of S3b's six steps, five are
built: step 1, the `check` member (e3ba66c8f); step 2, the written `domain` goal goes (7408bbe55);
step 3, the trust rule widened (7455da8f6); step 4, the guard is the deep `check` (b3701b120); and
step 5, a column that checks and does not generate ("S3b.5 — built", reviewed, gated, its spec
text applied 2026-12-11). The programs below are kept in
`docs/measurements/077-s3b/`.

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
   **SPLIT (user, 2026-12-11, "Yes, split it"), from what S3b.6's measure found:** five steps, each
   measured, reviewed and committed on its own, in this order.
   - 6a. The type test reads a function value's type (an operation's reference by its signature, a
     closure by the type the typer stamped on it). A value the host makes (a map, a stream, a
     cell) waits as it does today: moved to 6c (user, 2026-12-11, "Move them to 6c").
   - 6b. A sort with no constructors gets a domain whose dictionary carries its type's arguments,
     so `check` tests the whole type (`Marker[T = Int64]`, a function type).
   - 6c. An interface type (`Set`, `Stream`, `Map`) is checked deep, through the value's provider;
     with it, a value the host makes is read at its sort and the types its contents show. ADDED
     (user, 2026-12-12, "Add to step 6c"): a fact that holds a function value is found by a goal
     at its function type. The key a fact is filed under and the key a goal looks it up by are
     built from an arrow whose parameters' names do not count (kernel-language §4.4), so `fact
     fholder(h: inc)` answers `FH[E = (Int64) -> Int64].fholder(h: ?w)` (see "K failed nothing"
     under S3b.6b's back-outs for the measure and the cause). Built first, on its own, as 6c.1
     (2026-12-20; "6c.1 — a fact that holds a function value, found at its function type", at
     the end of this record). The rest of 6c waits on the revision of the hidden check
     (2026-12-20; "Revising the hidden check", at the end of this record).
   - 6d. An opaque sort, a constructor written as a type, a projection. A spec gets none: a value
     typed at one is refused at load. ADDED (user, 2026-12-12, "Yes" to adding it here rather
     than to a ticket of its own): a column whose type is written with a type constructor
     (`Concat`, `Without`, …) is read as the type it reduces to, by the typer at load and by the
     test at run time; today the typer refuses a value of the reduced type, and the column
     refuses every value (see "Type constructors are left out" under S3b.6b). ADDED too (user,
     2026-12-12, "Add to step 6d"): a column at a type with a higher-kinded parameter
     (`HK[F = Option]`) keeps the constructor written there bare, where the loader now expands it
     to `Option[T = ?T]` and refuses the clause's goal at load ("P failed nothing" under
     S3b.6b's back-outs has the measure and the site).
   - 6e. The columns a clause writes no type on, at the types that now have a domain.
   - 6f. ADDED (user, 2026-12-14, "We should remove it"): the kernel's type test is removed,
     `anthill.kernel.domain(?x, T)` and `anthill.kernel.__domain_guard(?x, T)`. "Is this value a
     `T`?" is one question, and `SortDomain[T = T].check(?x)` is its one answer. Proposal 060
     retired `domain` into `SortDomain` for a program, and 077 §9 refuses it in one, but the
     kernel still builds it in three places, each with what its removal needs, to be measured
     in the step:
     - the guard in front of a typed column's body, and a query's typed variable's, where the
       argument is unbound (step 4's "S"): the `check` in its place, which cost `cl` 931 steps
       where the guard cost 344;
     - the test of a column at a type with no domain (`HashSet`, `Map`, `Term`): a domain at
       every type a column can be at, which 6c to 6e build, or a refusal where none is;
     - the base case, where nothing is walked: a literal, a function value, a value of a sort
       with no constructors. There the test is the type's own `check`, not a builtin every
       type shares; a primitive's block no longer writes `fill(?x) :- domain(?x, Int64)`.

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

## S3b.2 — measured (2026-12-10)

Step 2 of the plan: the written `domain` goal goes. Measured on 4f0453ad4.

**The probe.** `docs/measurements/077-s3b/s3b2-probe.patch`, kept out of the build. It hooks the
three places the loader reads a goal a program wrote: a rule body's goals
(`note_written_domain_goal_sorts`), a constraint's body (`note_constraint_domain_goal_sorts`) and a
query's goals (`convert_query_terms`). With `ANTHILL_S3B2=log` it writes each `anthill.kernel.domain`
goal it meets to `ANTHILL_S3B2_LOG`: the place, the test, the span, the two operands and the arity.
Run over the workspace (`scripts/test.sh`, 13 480 / 0 / 26; the probe moves no verdict) and the
families (no hit). The log is `s3b2-census.tsv`.

```bash
git apply docs/measurements/077-s3b/s3b2-probe.patch
cd rustland && ANTHILL_S3B2=log ANTHILL_S3B2_LOG=<out>/census.tsv scripts/test.sh
git apply -R docs/measurements/077-s3b/s3b2-probe.patch
```

### C6. The written goals, by row

29 goals in 25 rows of 8 test files (36 lines in the log: a program several rows load is logged
once per row). None in the stdlib, in the examples' programs, in the families, or in the CLI's and
anthill-todo's suites. Beside them, one in documentation: the alphabet-words README's query
`anthill.kernel.domain(nil(), List[T = Letter])`. C4's "about 45" counted prose too.
`wi_7fp1m`'s `domain/2` goals are a relation of that test's own, not the kernel's, and
`wi_dapcn_s35d`'s are printed residuals.

| what the row is about | rows | the rows |
|---|---:|---|
| (a) a type test at a type with no variable, one step of the program | 9 | wf14z 2 (the test that narrows a value of some type), yr3n7 5 (one clause, `intdom`), wt8wg's `the_sorts_domain_relation_is_writable_from_a_rule_body` (its program writes two), 0jwyf's control `a_domain_goal_over_a_type_answers_either_way` |
| (b) a query at a type with no variable | 2 | 8dxvk's `query_domain_answers_an_operation_free_sort_by_provision` and `query_domain_refuses_a_parameter_spec_instead_of_answering_by_provision` (`domain(1, Marker)`, `domain(true, Marker)`) |
| (c) the written goal's own shape | 11 | 0jwyf 6 (a lambda or an `if` as the type, in a body, under `not`, in a disjunction, under a discharge, in a constraint), wi582 2 (a spec as the type, in a body and in a constraint), shed7's `a_written_domain_with_a_stray_operand_is_an_error` (a third operand), wt8wg's `a_written_conformance_goal_reads_its_type_through_the_view` (a written type operand's carrier) and `the_minted_name_does_not_shadow_the_kernel_goal` (the name written inside a sort) |
| (d) a type with a variable, or a type held in a variable | 3 | dapcn s35e's `a_domain_goal_binds_no_type_off_its_value` (`List[T = ?t]`), wt8wg's `a_written_bound_carrying_a_type_variable_is_read_off_the_value` (`List[T = ?e]`), 0jwyf's control `a_domain_goal_over_a_variable_loads_either_way` (`?t`, bound to `Int64`) |

Other places a program might write the name, MEASURED with the CLI:
- **An operation body** cannot: `operation isInt(x: Int64) -> Bool = anthill.kernel.domain(x,
  Int64)` is refused, "expected known operation or arrow-typed variable, got unknown functor".
- **The guard's name can be written.** `rule g(?x) :- anthill.kernel.__domain_guard(?x, Int64)`
  loads; `g(5)` holds, `g("a")` answers nothing, `g(?x)` waits.
- **A clause whose head is a kernel builtin loads, and adds answers** (`s3b2-builtin-head.anthill`).
  Over `fact anthill.kernel.domain(1, Int64)`, the query `anthill.kernel.domain(?x, Int64)` answers
  `?x = 1` definitely, beside the builtin's waiting answer. So it is every builtin, not `domain`
  alone: nothing in the loader asked whether a head is a builtin's. CORRECTED in the build: this
  line also said "`fact anthill.kernel.nonvar(1)` loads too", which is no evidence of it.
  `anthill.kernel.nonvar` is no builtin (the builtin is `anthill.reflect.nonvar`), so that fact
  declared a relation of the program's own, and it loads after the step too.

### C7. What `check` answers where `domain` did

MEASURED with the CLI over `s3b2-check-vs-domain.anthill`: `dX(?x) :- anthill.kernel.domain(?x, X)`
beside `cX(?x) :- SortDomain[T = X].check(?x)`.

| the type | the value | `domain` | `check` |
|---|---|---|---|
| `Int64` | `5` | holds | holds |
| `Colour`, derived | `red` | holds | holds |
| `List[T = Colour]` | `[red, blue]` | holds | holds |
| `Base`, no constructors | `boom("b")`, of a sort that refines `Base` | holds | holds |
| `Base` | `red` | nothing | nothing |
| each of the above | unbound | waits | waits |
| `List[T = Colour]` | `[red, ?y]` | holds: the outer type only | waits on `?y`: the whole value |
| `Hue`, a written domain of `hr` and `hg` | `hb` | holds | nothing: `check` agrees with `fill` (decision A) |
| `(Int64, Bool)` | `(1, true)` | **nothing** | holds |

The tuple row is a fault of the written goal: a tuple type written as an operand is read as a tuple
of two values. In a rule body, `?x <=> (1, true), anthill.kernel.domain(?x, (Int64, Bool))` is
refused at load, "expected TupleLiteral[_1 = Int64, _2 = Bool], got (_1: Int64, _2: Bool)". A typed
head at the tuple type holds of `(1, true)`. The fault goes with the written goal.

A waiting answer prints differently: `domain(?_, Colour)` before, `nonvar(?_), checkCase(?_)` after.
A primitive's still prints `domain(?_, Int64)`: its `check` is the outer-type test.

Where `check` cannot stand in today, each refused at load:
- **At the enclosing sort's parameter** (row 2, `s3b2-r2-check.anthill`). In `sort Wrap[T]`, `rule
  isT(?x) :- SortDomain[T = T].check(?x)` is refused: "a sort's type bracket on
  `anthill.reflect.SortDomain.check` in a rule body is not read". The refusal offers a requirement
  the clause states; written so, `rule isT(?x) :- SortDomain[T = T], SortDomain.check(?x)` is refused
  too, with `?x: T` or without: "no requirement of the clause covers this goal".
- **At a type with a variable, or a type held in a variable** (`s3b2-type-variable.anthill`).
  `SortDomain[T = List[T = ?t]].check([1, 2])` and `SortDomain[T = ?t].check(?v)` are refused: the
  bracket is not read. Written with `domain`, both load and answer.
- **At a type with no `SortDomain`.** `domain(?f, (Int64) -> Int64)` loads; `SortDomain[T = (Int64)
  -> Int64].check(?f)` is refused, "no provider answers `SortDomain[T = Int64 -> Int64]`". Step 6
  gives every type a `SortDomain`. C6 found no program that writes `domain` at such a type.
  CORRECTED in the build: 8dxvk's two query rows write it at `Marker`, an abstract sort with a
  parameter and no `SortDomain` (step 6), and wi582's at the spec `Summable`; each is refused in
  the build, saying the type "has no `SortDomain`" or "leaves its parameter `T` unwritten".
- **In a query.** A query reads no bracket before a goal: `Wrap[T = Bool].el(true)` and
  `SortDomain[T = Bool].fill(?x)` are refused as `SortDomain[T = List[T = Letter]].check(nil())` is,
  "a companion receiver's type bracket is not read in a query pattern — nothing lowers it … so the
  binding would be parsed and then dropped".
- **As a test that narrows** (`s3b2-narrow-domain.anthill`, `s3b2-narrow-check.anthill`). Over
  `fact holds(1)`, `fact holds("a")` and `fact holds(pt(x: 1, y: 2))`, `rule g(?r) :- holds(?v),
  anthill.kernel.domain(?v, Int64), ?r <=> U.ilen(?v)` loads, and `g(?r)` answers `?r = 1`. With
  `SortDomain[T = Int64].check(?v)` in its place it is refused at `U.ilen(?v)`: "expected Int64, got
  a value of some type … a test narrows `v` first — `domain`, `<=>` against a construction …".
  The typer narrows by the kernel goal only (`constrain_domain_test`).

## S3b.2 — the plan and the questions (2026-12-10)

**The plan.**
1. **The refusal.** One check where the loader reads a goal a program wrote: a rule body, at any
   depth (under `not`, in a disjunction, under a quantifier or a discharge), a constraint's body, and
   a query's goals (the CLI's `--pattern` and `--query-file`). A goal of `anthill.kernel.domain`,
   however the name is reached (qualified, or imported), is refused at its span. The text names the
   repair with the operands as written: "`anthill.kernel.domain` is not written in a program; the
   test is `SortDomain[T = Int64].check(?v)`". `__domain_guard`, the same test under the guard's
   name, is refused the same way. The goals the loader and the typer build are not touched: a typed
   head's guard and its conformance check, a sort with no constructors' `fill`, a primitive's
   `check`. None is read from source.
2. **Row 2.** The bracket at the enclosing sort's parameter is read in the sort's rule body. In
   `sort Wrap[T]`, `SortDomain[T = T].check(?x)` reads the dictionary the citation passes at `T`,
   as a typed column at `T` reads it. Proposal 077 §9 says so: "Its dictionary is threaded as
   `fill`'s … the citation's instance at a sort's parameter (row 2's `T`)". Then
   `Wrap[T = Bool].isT(true)` answers 1. A citation that leaves `T` free is read as it is for `el`.
   `fill` at the sort's parameter stays refused; its refusal names the typed column.
3. **The rows** (C6). (a): rewritten with `check`; each keeps its assertions. (b): as question 2
   decides. (c): each keeps its program and asserts the new refusal at the goal. The refusals they
   asserted (a type with no term form, a spec as the goal's type) are then reached by no program;
   their code goes where nothing else reaches it, measured in the build. The builtin's run-time
   check of its shape stays, since a host can build the goal; shed7's row builds the goal itself to
   reach it. (d): as question 3 decides.
4. **Documentation.** The alphabet-words README's query is rewritten (question 2). Its description of
   the domain relation, and tiny-sat's, are stale since SHED7 (a sort's domain is its `fill`); both
   are rewritten. The kernel-language sentences that show a written `domain` change with the step,
   all in §5.3: the type with no term form, "a test narrows it", the WI-742 paragraph's example, and
   the spec as the goal's type. Their text is agreed with the user after the build.
5. Back-outs, review and gate, as for step 1.

Not in step 2: the guard in front stays `__domain_guard` (step 4); a type with no `SortDomain` has no
`check` until step 6.

**Questions for the user.**
1. **Does `check` narrow, as `domain` did?** Over `s3b2-narrow-check.anthill`, `rule g(?r) :-
   holds(?v), SortDomain[T = Int64].check(?v), ?r <=> U.ilen(?v)`.
   (A) Yes: at a type with no variable, `check` narrows `?v` to that type, as `domain` did. `g(?r)`
   answers `?r = 1`. `check` holds only of an `Int64`, so it is the same test. The spec's list of
   tests names `check`. (B) No: the program writes another test (`<=>` against a literal, or a head's
   bound), and the list of tests loses `domain`.
   **DECIDED (user, 2026-12-10): (A), "Yes, check narrows".**
2. **A query.** The README's query, rewritten, is refused: a query reads no bracket before a goal.
   (A) A query reads the bracket before a relation's goal as a rule body reads it, and refuses a
   written `domain` as a rule body does. `SortDomain[T = List[T = Letter]].check(nil())` and
   `Wrap[T = Bool].el(true)` then answer. (B) A query refuses `domain`, and the repair is a rule:
   `rule isWord(?w) :- SortDomain[T = List[T = Letter]].check(?w)`, queried `isWord(nil())`.
   (C) A query keeps `domain` until it reads brackets.
   **DECIDED (user, 2026-12-10): (A), "Read brackets in queries".**
3. **A type with a variable, or held in a variable.** `rule twoTypes(?r) :- domain([1, 2], List[T =
   ?t]), domain(["a"], List[T = ?t]), ?r <=> 1` answers `?r = 1`; `rule r(?v, ?t) :- ?v <=> 1, ?t <=>
   Int64, domain(?v, ?t)` answers `?v = 1, ?t = Int64`. Neither has a `check` spelling.
   (A) Refused, with no repair to name: the type is written in the bracket, with no variable, or as
   the sort's parameter. The 3 rows become rows of the refusal. The builtin's answer at a bound with
   a variable is still reached by the typer's own goals; S3.5e's rows of a typed head hold it.
   (B) `check` at a type a variable holds: the dictionary is built at run time from the type.
   **DECIDED (user, 2026-12-10): (A), "Refused, no repair".**
4. **A clause whose head is a kernel builtin.** Over `fact anthill.kernel.domain(1, Int64)`,
   `anthill.kernel.domain(?x, Int64)` answers `?x = 1`. Every builtin admits such a clause.
   (A) Refused at load in step 2, for every builtin. (B) A ticket of its own. (C) Left.
   **DECIDED (user, 2026-12-10): (A), "Refuse in step 2".**
   **REVISITED (user, 2026-12-10), "Only the type tests".** The suite found what the question did
   not show: kernel-language §5.3 says a builtin and a program's clauses are additive (WI-899), and
   four rows hold it — `push_choice`, `struct_eq`, `unify` and `Additive.add` each take a written
   clause beside the builtin. MEASURED with the refusal off: over `rule push_choice(left(3),
   right(3)) :- true`, `answer(?n)` gives 1, 2 and 3; over `fact anthill.kernel.domain("a",
   Int64)`, `SortDomain[T = Int64].check("a")` holds. Asked again with both programs: (A) only the
   type tests, `anthill.kernel.domain` and `anthill.kernel.__domain_guard`, which no program writes;
   (B) every builtin, rewriting §5.3's WI-899 paragraph and the four rows. The user chose (A).

## S3b.2 — built (2026-12-10)

Built from the plan and the four decisions above. In the order a program meets it.

**The refusal** (`typing::rule_constraints::refuse_written_type_test`). A goal of
`anthill.kernel.domain` or `anthill.kernel.__domain_guard` that no pass built is refused at its
span, wherever the typer meets a goal: a rule body at any depth, a constraint's body, and a query.
A host-built query is typed by the same pass (`type_query`), so `kb.resolve*` refuses it too. The
goals the kernel builds carry the stamp of the pass that built them
(`NodeOccurrence::synthesized_by`): a typed head's guard and its fill, a typed query variable's, and
a sort's outer-type test (`fill_derive::OUTER_TYPE_TEST_PASS`, new in the step). The refusal is
`TypeError::WrittenTypeTest`, read as "type mismatch in domain.goal (type-test)".

The text names the `check` to write, with the operands as written, where that `check` loads:
"expected the type test a program writes, `SortDomain[T = Int64].check(?v)`, got
`anthill.kernel.domain`, the kernel's own test, which a program does not write". Where none loads it
says why, after "at `{the type}`, which": "is no type" (a lambda or an `if` as the operand), "leaves
its parameter `T` unwritten" (`Box`, `Marker`), "holds a variable" (`List[T = ?e]`, `?t`), "has no
`SortDomain`, so no `check` tests it" (`(Int64) -> Int64`, `Marker[T = Int64]`). The last one is
asked of the typer's own reading of the bracket (`fetch_at_goal`), so no refusal names a repair that
is refused in turn. Found while building it: an arrow type was quoted as `Int64) -> Int64`. The infix
desugaring spanned the outermost operator by its operands, and a parenthesized operand by its
inside. The chain's node now takes the span of the text as written (`parse::convert`, `BuildFrame::
Infix`; `SimpleTermStore::set_span`).

A tuple type names its `check`, and the `check` works: `SortDomain[T = (Int64, Bool)].check(?f)`
holds of `(1, true)` and not of `(1, 2)` (C7's last row).

**`check` narrows** (question 1). `constrain_check_test` narrows a committed goal's value to the
bracket's type where it has no variable, and to the parameter where the bracket is the enclosing
sort's parameter. `g(?r)` over `s3b2-narrow-check.anthill` answers `?r = 1`. Found by the rows: a
relation's column types are typed again off its stored clauses (`relation_goal_columns`), and by
then the typer has lowered the `check` to its dispatch. So over `rule onlyInt(?x) :- SortDomain[T =
Int64].check(?x)`, a rule body's `onlyInt(true)` was refused at load, and the query `onlyInt(true)`
answered nothing. A lowered goal now narrows as the goal written in its place
(`NodeOccurrence::synthesized_from`), and the query is refused with the rule body's text. One step-1
row moved with it: `chkWg(gl(v: 5, …))` is refused at the column now. Its refutation is asserted
through a relation whose column holds both values (`heldW`).

**Row 2** (`typing::block_members::lower_parameter_check_goal`). In `sort Wrap[T]`, `SortDomain[T =
T].check(?x)` reads the dictionary the citation passes at `T`, as a typed column at `T` reads it.
The clause takes `T`'s canonical variable into its frame, and the parameter read a typed column's
bound takes (`domain_param_read`). A citation pins the sort's parameter slots to what it writes there
(`typing::relation`). `Wrap[T = Bool].isT(true)`, `Wrap.isT(true)` and `Wrap[T = Wrap[T =
Bool]].isT(wrap(v: true))` answer 1. Of `holds(true)` and `holds(5)`, `viaSome` answers `true` alone.
`Wrap.isT(?x)` waits, printed `apply_check(?_, ?_)`.

`fill` at the sort's parameter stays refused. Its refusal now says a value of the sort's parameter is
filled by a typed column. Not in a provision's `where` block: there the repair is a condition of the
provision, as before. Found by `wi_v69ps_provision_rule_members_test`'s `Pair`, whose refusal lost
that repair. A block's rule is told by the name the block gives it (`Pair.fill#SortDomain`,
`KnowledgeBase::is_block_rule`); no written identifier holds a `#`.

**A query reads brackets** (question 2). The query converter reads the bracket before a relation's
goal, as a rule body's converter does (`load.rs`, `relation_receiver`). The loader's earlier refusal
of such a bracket is kept for a bracket on no relation. A rule member's goal at a concrete bracket
is lowered as a clause's is (`lower_query_member_goals`). A bracket the query does not read is
refused with the rule body's text, naming "a query" (`WrittenIn`): a bracket that holds a variable,
one on a relation that is no goal, and one in a quoted term. The alphabet-words README's query is
`SortDomain[T = List[T = Letter]].check(nil())`, which answers `true`.

**A clause of the kernel's type test** (question 4, narrowed; `LoadError::ClauseOfTypeTest`). A
fact or a rule whose head is `anthill.kernel.domain` or `anthill.kernel.__domain_guard` is refused,
its head written qualified, imported, or in `namespace anthill.kernel` reopened. Built first for
every builtin, and only after a sealed load. The suite then failed four rows that write a clause of
another builtin on purpose: `push_choice` (wi899), `struct_eq` (wi1090), `unify` (wi948) and
`Additive.add` (wi894). Kernel-language §5.3 makes a builtin and a program's clauses additive
(WI-899). Asked again with both programs, the user chose "Only the type tests". So every other
builtin stays additive: over `rule push_choice(left(3), right(3)) :- true`, `answer(?n)` answers
1, 2 and 3. Every load is held to it, the library's own included, since the library writes no clause
of a type test. Under `ANTHILL_TEST_FRESH_LOAD=1`, which loads the library and each program in one
call, the library's own clauses draw no such refusal: anthill-core's verdicts there are the default
recipe's, but for 6 rows that differ on HEAD too (the gate, below). So the row names no recipe, and
`wi_rah0z`'s `PINNED` has no entry for this file. An equation is none either: its head is its
connective.

**A query's typed variable at a spec.** Found by the step. Once no program writes the kernel's test,
the resolver's run-time refusal of a test at a spec ("a `domain` goal asks whether a value is a
`Marker`, a spec over its parameter `T`…") was still reached by one path: a query's typed variable.
`mixed(?x: Marker)` over `fact mixed(1)` and `fact mixed("a")` warned and answered both values, each
on a residual `domain(…, Marker)`. A rule's variable typed so is refused at load
(`provision::check_rule_sort_uses`). The query's is now refused where the query is typed
(`typing::typed_query_variable_goals`), with the same reason.

**The resolver's run-time checks are faults now.** No program writes the test, and nothing builds it
at a spec. So the builtin's check of its operands' shape, and its check of a spec as the type, are
reached only by a generator's fault. They stay, as loud errors that say so. The plan expected a host
to reach the shape check. It does not: a host-built query is typed and refused first, as shed7's row
shows ("with 2 positional and 1 named operands").

**Rows that moved**, each rewritten and saying so at its site:
- `wi_0jwyf` (7): each written goal refused at its place, saying why there is no repair. The
  controls: `SortDomain[T = Int64].check(?v)` answers, and a type holding a literal lowers.
- `wi_wt8wg` (3): the written conformance goal is refused at 13:39 and 14:23 naming its `check`; a
  minted name does not shadow the kernel's goal; a bound with a type variable is refused, with no
  repair. Each control loads the `check` version.
- `wi_8dxvk` (2): the host-built and written queries at `Marker` are refused ("leaves its parameter
  `T` unwritten"; at `Marker[T = Int64]`, "has no `SortDomain`"). A typed column at the
  operation-free `Marker` answers by provision, and at the spec it is refused.
- `wi582` (2): the written goal at `Summable` and at `Summable[T = Int64]` is refused, in a body and
  in a constraint.
- `wi_shed7` (1): the written goal with a stray operand is refused in a query; `check` at `String`
  answers over `gen`; at `Int64` the column is refused.
- `wi_dapcn_s35e` (1): R1's row is `a_domain_goal_at_a_type_with_a_variable_is_refused`.
- `wi_yr3n7` (1): `pdom` writes `SortDomain[T = Int64].check` inline. `check` at a primitive is the
  outer-type test, one relation more than the builtin: through the `intdom` wrapper the cost row read
  14 steps an element where it read 10.
- `wi_wf14z` (2): the test that narrows is `check`.
- `wi_v69ps_s3b_check_member_test` (1): `chkWg(gl(v: 5, …))` above.
- New: `wi_v69ps_s3b2_written_type_test_test` (10).
- anthill-cli `wi_5g28a_query_bracket_test` (3, found by the gate): its rows asserted that a query
  refuses a receiver bracket, "type bracket is not read in a query pattern". The query reads it now,
  as a rule body does (question 2): `Wrap[T = Colour].holds`, applied or paren-less, and with a tuple
  type in the bracket, answers `true` once. A new row shows the bracket is read, not dropped:
  `Wrap[T = Colour].el(5)` is refused at the column, where the unbracketed `Wrap.el(5)` answers (the
  fixture gains `rule el(?x: T) :- true`). Measured over that file: QC fails the four rows that read
  a bracket, the CLI panicking ("parse-only Term::ParseAux"); QB fails the same four, refused as
  before the step; the call-site row and the control pass under both.

**Documentation.** The alphabet-words and tiny-sat READMEs show a sort's domain as its derived
`SortDomain` provision, and the queries use `check`.

**Not changed.** The qualified spelling of an inherited member names nothing:
`anthill.reflect.SortDomain[T = Bool].fill(?x)` is refused in a rule body and a query alike, where
the imported `SortDomain[T = Bool].fill(?x)` answers (`fill` is `Fillable`'s, which `SortDomain`
provides). Measured before the step too.

### S3b.2 — back-outs (MEASURED 2026-12-10 and 2026-12-11)

One switch at a time over wi_tests and anthill-core's unit tests, optimized
(`docs/measurements/077-s3b/s3b2-backouts.py`, run by `s3b2-backouts.sh`). Each switch fails the rows
named and no other. T through QL were measured before the narrowing of question 4 and the review's
fix. That run's baseline, with the switches compiled in and none set, failed the four rows of other
builtins that the first cut refused (wi899, wi1090, wi894, wi948); they are left out below. BH, BB,
WI, FP, BK, QS, R1 and OV were measured after both, over a baseline that fails nothing (718 and
10 716). Every switch was then run again, unoptimized, over the two rows added since: NEW-ROWS
below. Short names for this file's rows: "clause refusal" is
`the_kernels_type_test_written_in_a_clause_is_refused_naming_its_check`, "query refusal" is
`the_kernels_type_test_in_a_query_is_refused_naming_its_check`, "narrows" is
`check_narrows_as_domain_did`, "row 2" is `a_check_at_the_sorts_parameter_reads_the_citations_dictionary`,
"query reads" is `a_query_reads_a_goals_bracket`, "query refuses" is
`a_query_refuses_a_bracket_it_does_not_read`, "type-test heads" is
`a_clause_of_the_kernels_type_test_is_refused`, "block's check" is
`a_blocks_check_at_the_parameter_reads_the_provisions_condition`, "spec-typed variable" is
`a_querys_typed_variable_at_a_spec_is_refused`. Step 1's "conditional own check" is
`a_conditional_blocks_own_check_waits_too`.

| switch | backs out | fails |
|---|---|---|
| T | the written kernel test not refused | clause refusal, query refusal; wi582's `a_written_domain_goal_at_the_spec_is_refused` and `a_domain_goal_in_a_constraint_is_refused_too`; wi_0jwyf's 7 (every written goal); wi_8dxvk's `query_domain_answers_an_operation_free_sort_by_provision` and `query_domain_is_refused_and_a_spec_column_too`; wi_dapcn_s35e's `a_domain_goal_at_a_type_with_a_variable_is_refused`; wi_shed7's `a_written_domain_with_a_stray_operand_is_an_error`; wi_wt8wg's 3 |
| S | the outer-type test not stamped by its pass | 161 of 718 unit tests and 10 496 of 10 715 rows: every load is refused at the library's own outer-type tests |
| ND | a concrete type's `check` named without asking for its `SortDomain` | clause refusal; wi582's spec row; wi_8dxvk's `query_domain_is_refused_and_a_spec_column_too` |
| UW | a parameter left unwritten said to be a variable | clause refusal; wi582's 2; wi_8dxvk's 2 |
| SP | an infix term spanned by its operands | clause refusal (the arrow quoted `Int64) -> Int64`) |
| BH | a clause of a type test not refused | type-test heads |
| BB | a block's `check` at the parameter lowered as a sort rule's | block's check |
| NC | `check` at a type with no variable narrows nothing | narrows; step 1's conditional own check; wi_shed7's stray-operand row; wi_wf14z's `a_column_of_no_common_type_is_of_some_type` and `a_relation_that_passes_a_column_of_some_type_on_is_of_some_type` |
| NP | `check` at the sort's parameter narrows nothing | row 2 |
| WR | a lowered `check` read as its dispatch | row 2, narrows; step 1's conditional own check |
| PL | `check` at the sort's parameter not lowered | row 2 |
| CP | a citation's sort-parameter slot not pinned | row 2 |
| QC | a query's converter reads no bracket on a relation | query refusal, query reads, query refuses, row 2; wi_8dxvk's query row; wi_shed7's stray-operand row |
| QB | the loader refuses that bracket before conversion | the same six as QC |
| QL | a query's rule-member goals not lowered | query refusal, query reads; wi_8dxvk's query row; wi_shed7's stray-operand row |
| WI | a query's unread bracket said to be in "a rule body" | query refuses |
| FP | `fill` at the parameter refused without naming the typed column | `fill_at_the_sorts_parameter_names_the_typed_column` |
| BK | a block's clause read as a sort's own | wi_v69ps_provision_rule_members_test's `a_block_this_stage_does_not_load_is_refused` (`Pair` loses "a condition of the provision") |
| QS | a query's typed variable at a spec not refused | spec-typed variable |
| R1 | S3.5e's R1: the builtin binds a bound's variables to the value's type | none, BY DESIGN (OV) |
| OV | not a back-out: a panic wherever R1 would bind | wi_dapcn_s2's `a_lambda_in_a_collection_is_typed_by_its_body` |

NEW-ROWS, MEASURED 2026-12-11 (unoptimized, the two rows only): every switch passes type-test heads
and block's check but S, which fails both at the load, as it fails every load. So each is held by its
own switch alone, BH and BB above.

**R1 and OV, read together.** R1 fails no row. OV says why. Once no program writes the test, the one
bound with an open variable the builtin still meets is a column the typer inferred. Over `rule
firstOf(?fs, ?r) :- ?fs <=> [?f], applyAny(?f, ?r)`, `firstOf` writes no bound, and its column `?fs` is
`List[T = () -> X]`. `firstOf([lambda () -> 5], ?r)` is checked at that bound with `X` open, and R1
would bind `X` to `Int64` (printed: "`List[T = () -> ?_]` of `[(()) => 5]`, pinned `_ = Int64`").
Nothing else reads that `X` at run time, so the binding moves no answer. A program where it would
move one has a type variable two goals share, which a citation must fix: `mixed(?x), mixed(?y),
same(?x, ?y)` over `same[T](?a: T, ?b: T)` is refused where it is typed ("nothing fixes `same`'s
type parameter `T` … A relation reads no type off a value"), in a query and in a rule body alike.

### S3b.2 — reviewed (/code-review high, 2026-12-11)

Three findings.

1. **Fixed.** A provision block's `check` at the sort's parameter, with no condition on the
   provision, passed a value of any type. `lower_parameter_check_goal` read the block's rule as a
   rule of the sort and lowered the goal through a citation's dictionary. No citation passes a block
   rule one, so the read was routed by nothing, and the check held at some type. Over
   `provides SortDomain[T = Box[T = T]] where rule fill(?x) :- ?x <=> box(v: ?v), SortDomain[T =
   T].check(?v)`, `SortDomain[T = Box[T = Int64]].check(box(v: true))` held (MEASURED). Before the
   step the routing refused that goal, naming the provision's condition. Now a block's rule, and a
   `check` copied from one, is left to the routing again: one refusal, the one `fill` gets there.
   With the condition written, the box of a `Bool` is refuted and the box of an `Int64` passes. Row:
   `a_blocks_check_at_the_parameter_reads_the_provisions_condition` (switch BB).
2. **Fixed.** Where the parameter read could not be built, the clause kept the frame slot just
   added for it. The read fails only where `SortDomain` has no carrier or the kernel no dictionary,
   so it is now an `expect`, a fault.
3. **Skipped.** `constrain_check_test` narrows at any sort's parameter, not only the clause's own.
   A bracket at another sort's parameter is refused by the routing, so at most a second refusal
   follows. The constraint walk does not know its clause, and threading it in is more than the nit.

### S3b.2 — gate (2026-12-11)

- `scripts/test.sh`: 13 487 passed, 3 failed, 26 ignored. The 3 were anthill-cli's
  `wi_5g28a_query_bracket_test` rows, which asserted the query's old refusal of a receiver
  bracket. They are rewritten (rows that moved, above), and `cli_tests` then passes, 335 / 0.
- `scripts/families.sh`: green, no verdict moved.
- `ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p anthill-core`: 12 396 / 0 / 9.
- `ANTHILL_TEST_OPT=2 ANTHILL_TEST_FRESH_LOAD=1 scripts/test.sh -p anthill-core`: 12 390 / 6 / 9. The
  6 fail on HEAD (4f0453ad4) under the same recipe too, MEASURED: `wi_2ksaa`'s
  `a_sort_nothing_provides_is_its_own_provider`, four of `wi_5cz9f`'s, each refused at 139:35,
  "`Additive.neg.dispatch` … `ProjAdditive` provides it but leaves `X` open" (a program's provider
  loaded in one call with the library changes how a library call dispatches), and `wi_64272`'s
  `a_later_load_may_not_make_a_sealed_specs_member_a_row`, whose subject is a later load, which the
  one-call recipe has none of. None of the 6 is this step's.
- scaland: not run. The step changes no stdlib file.

### S3b.2 — the spec text (kernel-language §5.3, §5.4; applied 2026-12-11)

Agreed with the user (2026-12-11, "Apply as shown"). Each change is to `docs/kernel-language.md`.
Short sentences, one idea each. Two examples gained the program they were measured over, where
the paragraph they land in would otherwise read them against another one: (G) is written over
`rule el(?x: T) :- true`, since that §5.4 paragraph's own `el` reads `src`; and (H) defines
`applyAny`, `operation applyAny[X](f: () -> X) -> X = f()`. (E)'s `mixed(?x: Summable)` was
measured over a `Summable` declared as wi582 declares it: the query is refused with its reason.
The spec's other mentions of `domain(…)` are the guard the kernel generates (§5.3's typed head,
the carrier-selecting guard of WI-742) or a sort's own `domain` relation, its value face; none has
a program write the kernel's test.

**(A) A program does not write the kernel's test** (§5.3, a new paragraph after "*Not yet*: a
typed column's guard is the conformance check, not `check`."):

> **A program does not write the kernel's type test** (proposal 077 §9).
> The kernel's tests are `anthill.kernel.domain(?x, T)` and `anthill.kernel.__domain_guard(?x, T)`.
> The kernel builds them: a typed column's guard, a query's typed variable's, and the `fill` of a
> sort with no constructors.
> A program writes `SortDomain[T = X].check(?x)` instead.
> A goal of a kernel test in a rule body, a constraint or a query is refused where it is typed.
> If a `check` loads in its place, the refusal names it.
> `domain(?v, Int64)` names `SortDomain[T = Int64].check(?v)`.
> If none loads, the refusal says why: the type holds a variable, leaves a parameter unwritten, is
> no type, or has no `SortDomain`.
> `domain(?v, List[T = ?e])` is refused so, with no repair.
> A fact or a rule whose head is a kernel test is refused too.
> Such a clause would pass a value the test refutes.
> Over `fact anthill.kernel.domain("a", Int64)`, `SortDomain[T = Int64].check("a")` would hold.
> Every other builtin is additive with a program's clauses (§5.3, WI-899).

**(B) `check` at the sort's parameter** (§5.3, after "Under a requirement `SortDomain[T = A]`,
`SortDomain.check(?x)` reads the requirement's."):

> In a rule of `sort Wrap[T]`, `SortDomain[T = T].check(?x)` reads the dictionary the citation
> passes at `T`.
> Over `rule isT(?x) :- SortDomain[T = T].check(?x)`, `Wrap[T = Bool].isT(true)` holds.
> `check` narrows its value, as every test does: there, `isT`'s column is `T`.
> `fill` at the parameter is written as a typed column: `rule el(?x: T) :- true`.
> In a provision's `where` block, the parameter's `check` reads the provision's condition (§8.7).
> `provides SortDomain[T = Box[T = T]] :- SortDomain[T = T] where rule fill(?x) :- ?x <=> box(v:
> ?v), SortDomain[T = T].check(?v) end` loads.
> Without the condition, that `check` is refused.

**(C) The tests that narrow** (§5.3, the sentence "a demand on it … is refused until a test narrows
it: `domain(?v, T)`, `<=>` against a construction or a literal, or a head's bound."): `domain(?v,
T)` becomes `SortDomain[T = X].check(?v)`.

**(D) A type with no term form** (§5.3, the sentence "So is a `domain(?v, T)` goal whose `T` is no
type — a lambda, an `if` — wherever in the clause it stands."): deleted. (A) covers it: the goal is
refused whatever its `T`, and the refusal says "is no type".

**(E) A spec as a variable's type** (§5.3, "… and as the type of a `domain(?x, Summable)` goal
written in the body of a rule or of a constraint. The same source goal in a query reports a
diagnostic rather than answering by provision, including under negation; qualified sort operands,
aliases and nested type positions have the same verdict (WI-20261006-8DXVK)."):

> … in either spelling of the head.
> A query's typed variable at such a spec is refused too: `mixed(?x: Summable)`.
> Qualified sort names, aliases and nested type positions have the same verdict
> (WI-20261006-8DXVK).

**(F) A query's typed variable** (§5.3, "… and `?o: Option`, whose type leaves a parameter
unwritten, is refused, as is `?b: String` over an `Int64` column."): add "and `?x: Summable`, a spec
over its parameter, as a rule's variable is".

**(G) A query reads a goal's bracket** (§5.4, the bracket paragraph, after "… and so does the goal
through an alias that fixes `T`."):

> A query's goal reads the bracket as a rule body's does.
> `Wrap[T = Bool].el(true)` holds, and `Wrap[T = Bool].el(5)` is refused at the column.
> A spec's rule member is lowered there too: `SortDomain[T = Int64].check(5)` holds.

**(H) The example of a bound with a variable** (§5.3, "A bound with a type variable in it is
decided at some instance of the variable, and the goal does not bind it: `domain([1, 2], List[T =
?t])` holds and leaves `?t` open, so `domain(["a"], List[T = ?t])` holds after it."): the example is
a written goal. The rule stands (R1 and OV above); the example becomes the column the typer infers:

> A bound with a type variable in it is decided at some instance of the variable.
> The check binds none of its variables.
> A column the typer infers can hold one.
> Over `rule firstOf(?fs, ?r) :- ?fs <=> [?f], applyAny(?f, ?r)`, `?fs` is `List[T = () -> X]`.
> `firstOf([lambda () -> 5], ?r)` checks the list at some `X`, and binds no `X`.

## S3b.3 — measured (2026-12-11)

Step 3 of the plan: the trust rule widened. Measured on 7408bbe55.

**The census again, at the step's base.** The census probe (`s3b-probe.patch`) on 7408bbe55, in a
worktree, over the workspace (13 491 / 0 / 26; the families green; the probe moves no verdict). The
kinds of C1, within a few sites of it:

| the slot, and why | sites | tests |
|---|---:|---:|
| trusted (YFD7F) | 34 | 34 |
| plain: an operation body's citation, at a column its argument binds | 584 | 193 |
| plain: an operation body's citation, at a column it generates | 174 | 129 |
| plain: the callee's bound has a variable, and the goal is no recursion of the clause on itself | 235 | 161 |
| plain: a variable the clause did not establish | 192 | 180 |
| plain: a constant (`red`) | 178 | 126 |
| plain: a construction with no variable (`wrap(v: 1)`) | 176 | 145 |
| plain: a call (`f(x)`), with no variable / with one | 8 / 3 | 10 / 3 |
| plain: a construction with a variable | 9 | 20 |
| plain: a tuple with no variable | 3 | 14 |
| plain: a goal under `not` or a quantifier | 31 | 46 |
| plain: a clause holding a cut | 3 | 19 |
| plain: established, at another type than the bound | 4 | 4 |
| plain: no head slot for the column | 4 | 8 |
| plain: a written domain's clause | 6 | 13 |
| a column with no `fill` (C5) | 55 | 41 |
| a query's goal | 323 | 242 |

A trusted slot dropped a column's guard and `fill` 1 784 times, in 20 tests.

**The rule, built in the tree and run.** The workspace with the wider rule (below), at its first
build: 13 485 / 7 / 26. The 7 are H6323's map rows, one fault: `genHas[M](?x: M, …)` cited as
`genHas(m(), "a")` puts `M` at `Map[K = String, V = Int64]`, an interface type with no
`SortDomain`, and the trusted slot asked for its dictionary. Fixed: a type with no domain is not
trusted (below). No other row moved.

A probe kept out of the build (`ANTHILL_S3B3_PROBE`, in the resolver where a trusted column is
opened) logged each trusted column's value as its clause opened: 3 376 ground and 13 not (a few
more lines were garbled by threads writing at once). About 3 400 trusted columns, where HEAD had
1 784. The 13 are each a rule calling a rule, the caller's own typed column holding the value, its
`fill` after its body generating it: `viaColour(?x: List[T = Colour]) :- pick(?x)`, `cited(?x:
(Colour, Size)) :- any(?x)`, YFD7F's `a_trusted_call_leaves_its_generation_to_the_caller`. No
operation body's citation met a value with an unbound part, in the whole suite.

**Found by the step's own rows**, each fixed in the build:
- **An operation body's citation at a value with an unbound part.** A rule body may call an
  operation with an unbound argument (068 §2), and the body's citation then binds the column to the
  caller's unknown:

  ```anthill
  rule isColour(?c: Colour) :- true
  operation colourCount(c: Colour) -> Int64 effects {Error} = isColour(c).takeN(9).length()
  rule viaBridge(?n) :- ?n <=> colourCount(?c)
  ```

  `viaBridge(?n)` answered `?n = 2` before (`isColour`'s `fill` generates `red` and `green`) and
  `?n = 1` trusted (the `fill` ran as no goal). Trust must change no answer, so the citation is
  trusted only where its argument values are ground.
- **A list literal was not trusted.** In a rule body `[red, green]` is a construction of `cons` and
  `nil`, and `cons`'s `tail` names the sort at its own parameter by another variable than the one
  the check put at the bound's argument: the tail's type stayed open. Fixed: a field is read as a
  destructured field is (`field_type_at`).
- **A call that raises.** A goal's argument that is a call is reduced before the callee's clause
  opens; a raise inside the body is caught at the bridge, and the call stays in the goal as
  written. The callee's guard is what refuted it:

  ```anthill
  entity oops(why: Int64)
  operation boom() -> Colour effects {Error[T = oops]} = Error.raise(oops(why: 1))
  rule viaBoom(1) :- isColour(boom())
  ```

  `viaBoom(?n)` answered nothing before, and `viaBoom(1)`, definite, trusted. Fixed: a call is
  trusted only where its operation declares no effect. Such a call always reduces, to a value of
  its declared result type. A pure call's value is the reduced one where the callee reads it:
  `isRedF(theRed())` over `rule isRedF(?c: Colour) :- redFact(?c)` and `fact redFact(red)` holds,
  trusted or not.

## S3b.3 — built (2026-12-11)

In the order a call meets it.

**The evidence rule** (`typing::trusted_columns`). What a clause establishes on the way to a goal,
and what an argument conforms to, are as before (YFD7F S2), with these added:
- **The argument.** A nullary constructor of the bound's sort (`red`). A construction of one whose
  every field is written with an argument that conforms at the field's type in the bound
  (`box(v: red)`; `box(v: ?c)`, `?c` established): a parameter of the sort is its argument there,
  and the sort at its own parameters is the bound itself (`field_type_at`); any other field type
  with the sort's parameters substituted, where that leaves no variable. A list literal is such a
  construction. A tuple: each component written once, positional at its position and named by its
  label, each conforming at its own type. A call that holds no variable, of an operation with no
  type parameter that declares no effect, at its declared result type or narrower (type
  preservation; the type the clause's typing met the call with is not read). A generic
  operation's call is not trusted, nor one of an operation that may raise.
- **The bound.** Where it has a variable and the goal is no recursion of the clause on itself, the
  type the goal fixes it at (`rule_goal_routes::column_bound_at_goal`, from the goal's column types,
  `stamped_param_at`), where that has no variable. A type there with no domain (an interface:
  `Map`) is passed as it is (077 S3.3) and is not trusted: a trusted slot always wraps a dictionary
  (060.1 §8.18).
- **The path.** A goal under `not` (it runs once its goal is ground, which the clause's own `fill`
  walks after the body whatever the negation answered); in a bounded quantifier's body (`forall ?x
  in ?l`, `some ?x in ?l`, the conjunction or the disjunction of its instances in the clause's own
  frame), the binder at the element type of the list where the clause established it; among a
  `forall … -:`'s consequents, which run as goals of the clause (its binders are rigid witnesses
  nothing establishes, its antecedents assumptions).

**An operation body's citation** (`relation::citation_requirement_routes`). A typed column's read,
at a column the citation's argument binds, is routed `__trusted(route)`; a column the citation
leaves free is generated, and keeps the plain route. The argument is a value of the body, at the
column's type or narrower as the typer checked the citation (`types_compatible`, or the pin at a
bound with a variable). Eval builds the dictionary of the inner route in the citing frame and hands
`__trusted(d)` (`Interpreter::citation_requirements`, `resolve::trusted_slot_value`), where every
argument value is ground (`build_relation_value`); otherwise every slot of the citation is handed
plain (`resolve::without_trust`), and the callee checks and fills.

**A written domain.** Every kind above but the established variable says only that the value is
of its type. That is that it is in the type's domain only where the domain holds every value of
the type: derived from the constructors, the outer-type test, or none. A written domain may list
fewer (found by the review, below). So a construction is trusted only at a sort whose domain is
derived, and a call's value and an operation body's citation only at a type with no variable
every sort of which — through its arguments, a tuple's components and its constructors' field
types — has a domain that is not written (`trusted_columns::domain_holds_every_value`). So is an
established variable at a type narrower than the column's: its check says only that the value is
of the column's type (found applying the spec text, below).

**A count**, for the rows: `resolve::trusted_columns_by_this_thread`, one per trusted column the
search opens.

**Rows**: `wi_v69ps_s3b3_typechecked_arguments_test` (16), each driving goals and asserting the answers and
how many columns opened trusted, with a control beside the kind. One row of the suite moved:
YR3N7's `a_checked_list_costs_what_a_clause_per_constructor_costs` measured a typed list's check
through rule goals that pass the literal list (`t1 :- only_lp([Product(1, 2)])`). Those goals are
trusted now, and the list is not walked. The row now measures the check through query goals,
which are never trusted, and asserts that the rule goals' cost no longer grows with the list.

**Left untrusted**, each keeping its check: a query's goal; a variable no goal of the clause
established; a call with a variable, of a generic operation, or of one that declares an effect; a
goal of a clause holding a cut (decided); a construction that leaves a field unwritten; a type
with no domain (step 6); a value at a type a written domain checks, but a variable the clause
established at that type itself, which its own check covers.

### S3b.3 — back-outs (MEASURED 2026-12-11)

One switch at a time (`docs/measurements/077-s3b/s3b3-backouts.py`, run by `s3b3-backouts.sh`).
Two runs. The first, optimized, over wi_tests and anthill-core's unit tests: with the switches
compiled in and none set, 718 and 10 727 passed, and the one row that failed was YR3N7's cost row,
then rewritten (above). The second, unoptimized, over the final rows of this step's file and
YR3N7's row, every switch again, EF added: with none set, 18 passed. In both, each switch failed
the rows named and no other. The rows are this step's file's, but for YR3N7's cost row (YR3N7) and
H6323's seven map rows (H6323).

| switch | backs out | fails |
|---|---|---|
| OB | an operation body's citation hands its column the plain dictionary | `an_operation_bodys_citation_is_trusted`; `a_citation_at_a_value_with_an_unbound_part_is_not_trusted` (`viaBridgeRed`) |
| IN | a bound with a variable not read at the type the goal fixes it at | `a_bound_the_goal_fixes_is_read_there`, `a_tuple_is_trusted` |
| CO | a literal not trusted | `a_bound_the_goal_fixes_is_read_there`; YR3N7 |
| NC | a nullary constructor not trusted | `a_constructor_and_a_construction_with_no_variable_are_trusted`, `a_list_literal_is_trusted`, `a_tuple_is_trusted`; YR3N7 |
| CG | a construction with no variable not trusted | `a_constructor_and_a_construction_with_no_variable_are_trusted`, `a_list_literal_is_trusted`; YR3N7 |
| CV | a construction with a variable not trusted | `a_construction_with_an_established_variable_is_trusted`, `a_list_literal_is_trusted` |
| TU | a tuple not trusted | `a_tuple_is_trusted` |
| CL | a call not trusted | `a_call_with_no_variable_is_trusted` |
| EF | a call of an operation that declares an effect trusted | `a_call_with_no_variable_is_trusted`: `viaBoom(1)` holds |
| NO | a goal under `not` not on the path | `a_goal_under_not_is_trusted` |
| QU | a goal under a bounded quantifier not on the path | `a_goal_under_a_bounded_quantifier_is_trusted`; `a_quantifier_binder_at_a_narrower_sort_is_trusted_where_the_domain_holds_every_value`, at its control `viaSquares` (0 trusted, not 2) |
| FI | a goal among a `forall … -:`'s consequents not on the path | `a_consequent_of_forall_impl_is_trusted` |
| BT | a bounded quantifier's binder not typed at the element type | `a_goal_under_a_bounded_quantifier_is_trusted`; `a_quantifier_binder_at_a_narrower_sort_is_trusted_where_the_domain_holds_every_value`, at its control `viaSquares` (0 trusted, not 2) |
| GR | an operation body's citation trusted whatever its arguments hold | `a_citation_at_a_value_with_an_unbound_part_is_not_trusted`: `viaBridge(?n)` answers 1, not 2 |
| ND | a type with no domain trusted | `a_type_with_no_domain_is_not_trusted`; H6323. Each at the dictionary builder's assertion, "a fillable bound is a tuple or has a head with a domain" |
| FT | a construction's field read only through the sort's parameters | `a_list_literal_is_trusted`; YR3N7 |
| WD | a construction trusted at a sort whose domain is written | `a_constructor_a_written_domain_leaves_out_is_not_trusted`: `viaHb(1)`, `viaBoxHb(1)`, `viaPaletteC(1)` hold |
| DV | a call's and an operation body's value trusted at a type a written domain checks | `a_value_at_a_type_a_written_domain_checks_is_not_trusted`: `viaCallHb(1)`, `viaPalette(1)` hold, `hbCount()` is 1; `a_variable_at_a_narrower_sort_is_trusted_where_the_domain_holds_every_value`; `a_quantifier_binder_at_a_narrower_sort_is_trusted_where_the_domain_holds_every_value` |
| NA | a variable the clause checked at a narrower type trusted whatever the column's domain | `a_variable_at_a_narrower_sort_is_trusted_where_the_domain_holds_every_value`: `viaCircle(circle(r: 2))` holds, trusted; `a_quantifier_binder_at_a_narrower_sort_is_trusted_where_the_domain_holds_every_value`: `viaCircles([circle(r: 2)])` holds, trusted |

EF, WD and DV were added after the first run, each with the fix it backs out, so they were run in
the second only; that run was made again after the review, over the 14 rows (20 with none set). In
the first run ND failed every row of this step's file, at the load of the program they share; the
no-domain row then got a program of its own, and the second run measured ND as above. NA was added
with the fix found applying the spec text (below). It puts back the code as it was before that
fix, under which the gate had passed, so it fails no row outside this file by construction. After
that fix was reviewed (below), every switch was run again, unoptimized, over the 16 rows and
YR3N7's (22 passed with none set): each failed the rows named and no other.

**Passing under every switch, by design:** the controls beside each kind (`anyBox`, `viaGeneric`,
`everyColour`), which nothing trusts.

**The literal was trusted before this step** (YFD7F's evidence rule read a literal at its sort),
and no YFD7F row failed under CO: no row drove it. This step's bracket row (`el(true)`) and
YR3N7's cost row (`Product(1, 2)`'s fields) now do.

### S3b.3 — reviewed (/code-review high, 2026-12-11)

Two findings, both fixed, each with a row and a switch:
- **A constructor at a sort whose domain is written.** `Hue` declares `hr`, `hg` and `hb`, and its
  `SortDomain` block's `fill` lists `hr` and `hg`. The query `isHue(hb)` answers nothing, and
  `viaHb(1) :- isHue(hb)` held, trusted; so did `box(v: hb)` at `Box[T = Hue]`. Fixed: a
  construction is trusted only at a sort whose domain is derived from its constructors (WD).
- **A value the typer has at such a type.** The same at a call (`isHue(theHb())`), at an
  operation body's citation (`hueCount(hb)` counted 1), and at a derived sort whose field is
  at `Hue` (`isPalette(thePalette())`, `entity Palette(main: Hue)`). Fixed: such a value is
  trusted only where the domain at the column's type holds every value of it (DV).

Checked and not a finding: a named tuple's components are matched by label, so a permuted literal
(`(b: 2, a: 1)` at `(a: Int64, b: Int64)`) is trusted. Permutation is subtyping (kernel-language
§4.5), and the derived check admits it: the query `anyAB((b: 2, a: 1))` holds. A wider literal is
not trusted (the counts differ), and the check admits it too.

### S3b.3 — gate (2026-12-11)

`scripts/test.sh` 13 505 / 0 / 26. `scripts/families.sh` green, no verdict moved.
`ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p anthill-core` 12 410 / 0 / 9.
No stdlib file changed, so scaland was not run.

Again after the fix found applying the spec text (below): `scripts/test.sh` 13 506 / 0 / 26, the
new row the one more. `scripts/families.sh` green, no verdict moved.
`ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p anthill-core` 12 411 / 0 / 9.

Again after that fix's review was fixed (below): `scripts/test.sh` 13 507 / 0 / 26, the split row
the one more. `scripts/families.sh` green, no verdict moved.
`ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p anthill-core` 12 412 / 0 / 9.

### S3b.3 — the spec text (agreed with the user 2026-12-11, "Apply as shown"; applied)

kernel-language §5.3, the paragraph "**A typed column is checked where its value enters the typed
program, not again inside it**". Its first two sentences stay. From "The caller has that evidence …"
to its end is new. The whole paragraph, as it reads there:

> **A typed column is checked where its value enters the typed program,
> not again inside it** (WI-20261124-YFD7F). A goal of a rule body hands
> each typed column of its callee that has a domain either the column's
> dictionary — the callee checks and fills its argument as above — or that
> dictionary with the caller's evidence that the argument conforms, and the
> callee then runs neither the column's guard nor its fill.
>
> The caller has that evidence for an argument it has ESTABLISHED at the column's type:
>
> - one of its own typed columns that has a fill;
> - a part of one destructured by a `<=>` on the way to the goal, at its field's type
>   (`?t` of `?l <=> cons(head: ?, tail: ?t)`, `?l` a `List[T = Int64]`, is a `List[T = Int64]`);
> - the variable of a bounded quantifier over such a list, at its element type (`?x` of
>   `forall ?x in ?l`);
> - a literal, or a constructor with no fields (`red`);
> - a construction whose every field is written with such an argument (`box(v: red)`, and
>   `[red, ?c]` where `?c` is one), and a tuple whose every component is;
> - a call with no variable, of an operation with no type parameter that declares no effect, at
>   its declared result type (`theRed()`).
>
> The first three are the caller's check itself.
> The last three say only that the value is of its type.
> So they are evidence only where the type's domain holds every value of the type.
> It does where no sort the type reaches has a written domain.
> A written domain may list fewer values than its sort has.
> `isHue(hb)` is refuted where `Hue`'s domain lists `hr` and `hg`, though `hb` is a `Hue`.
>
> "On the way to the goal" is through the clause's conjunctions, the branch of `|` the goal is in,
> a `not`, a bounded quantifier's body and a `forall … -:`'s consequents.
>
> The type is the one the caller's CHECK established, never the goal's own unification.
> It must be the callee's column type, or narrower.
> Where the column type has a variable, there are two cases.
> In a goal of the clause's own relation reaching the clause itself, it is the column's own type at
> its own variables (`memU` on its own tail).
> In any other goal, it is read at the type the goal fixes it at.
> `Wrap[T = Bool].el(true)` over `rule el(?x: T)` is at `Bool`.
> A type there with no domain is passed as it is, and is not trusted.
>
> So the caller's check covers the value, or its caller's where it was trusted in turn.
> It goes down to a goal handed none: a query's, or a host's.
> A value from outside is checked once, where it enters, and its holes are filled there.
> `rule outerPair(?l: List[T = Bool]) :- pair(?l)` answers `pair`'s four lists, filled by
> `outerPair`'s fill.
> `memT(?x: Int64, ?l: List[T = Int64])`'s recursion on its own tail walks the list once: n steps
> where it took n².
>
> An operation body's citation hands the evidence for a column its argument binds.
> The argument is a value of the column's type: the citation was typed so.
> So it is handed only where that type has no variable and its domain holds every value of it.
> It is handed only where the argument's value is ground.
> An operation a rule body calls may hold the caller's unknown there, and the callee's fill is what
> generates it.
> A column the citation leaves free is generated, and is handed the plain dictionary.
>
> Every goal of a clause that holds a cut is handed the plain dictionary.
> The cut would commit past the cells a trusted callee's fill no longer fills before it.

What it changes in the text there now:
- It adds the kinds of evidence step 3 built, and the rule a written domain sets.
- It removes "A goal under a negation or a quantifier … is handed the plain dictionary": such a
  goal is now on the way to the goal.
- "down to a goal handed none: a query's, a host's, a citation's" loses "a citation's": an
  operation body's citation now hands evidence, where its argument is ground.
- The cut sentence stays, split in two.

### S3b.3 — found applying the spec text (2026-12-11)

The applied paragraph says the established type "must be the callee's column type, or narrower".
A probe of the narrower case found that a variable the caller checked at a NARROWER sort was
trusted at a column whose domain is written, and the goal held where the column's check refutes
the value:

```anthill
sort Shape
  provides SortDomain[T = Shape] where
    rule fill(circle(r: 1)) :- true
  end
end
enum Circle requires Shape
  entity circle(r: Int64)
end
rule isShape(?s: Shape) :- true
rule isCircle(?c: Circle) :- true
rule viaC(?c: Circle) :- isShape(?c)
rule viaU(?c) :- isCircle(?c), isShape(?c)
```

The query `isShape(circle(r: 2))` answers nothing. `viaC(circle(r: 2))` held: `?c` is `viaC`'s own
column, checked at `Circle`, which admits `circle(r: 2)`, and the goal handed `isShape` its trust.
The control `viaU(circle(r: 2))`, whose `?c` no column of its own checked, answers nothing. The
build of 7408bbe55 answers the same: YFD7F's evidence rule compared the established type with the
bound by `types_compatible`, which admits a narrower type. Step 3 widened its reach: the binder of
`forall ?x in ?l`, `?l` a `List[T = Circle]`, was trusted at `Shape` the same way
(`viaCircles([circle(r: 2)])` held).

A sort that is refined has no constructors (§5.1): its domain is the outer-type test, or written.
The outer-type test holds every value of the type, a refining sort's included. A written one may
not.

**Fixed.** A variable established at a type narrower than the column's is trusted only where the
column type's domain holds every value of it (`domain_holds_every_value`, the test the call arm
takes). At the column's type itself (`views_structurally_equal`) it is trusted as before: the
caller's check is the callee's. Rows:
`a_variable_at_a_narrower_sort_is_trusted_where_the_domain_holds_every_value`, with `viaSquare` as
its control (`Square` refines `Figure`, whose domain is the outer-type test), trusted; and
`a_quantifier_binder_at_a_narrower_sort_is_trusted_where_the_domain_holds_every_value`, the same
through `forall ?x in ?l`, with `viaSquares` as its control. Switch NA puts back the old reading.

**The spec text** (agreed with the user 2026-12-11, "Add them"; applied). In the paragraph applied
above, after "It must be the callee's column type, or narrower.":

> At a narrower type the caller's check says only that the value is of the column type.
> So a narrower type is evidence only where the column type's domain holds every value of it.
> `viaC(?c: Circle) :- isShape(?c)` is refuted at `circle(r: 2)`, where `Circle` refines `Shape`
> and `Shape`'s domain lists `circle(r: 1)`.

### S3b.3 — the fix reviewed (/code-review high, 2026-12-11)

Over `trusted_columns.rs`, this step's rows and the switches. No correctness finding. Three nits,
fixed:
- **The quantifier case was not measured under NA.** The one row asserted `viaCircle` before
  `viaCircles`, so under NA it stopped at `viaCircle`, and it dated both to YFD7F, where a
  quantifier's binder is on the path only since step 3. Split: the quantifier binder has a row of
  its own, with `viaSquares` as its control, trusted one column per element.
- **A literal took no domain test**, where the spec text applied above says a literal is evidence
  only where the type's domain holds every value of it. It takes `domain_holds_every_value` now.
  No program reaches a literal at a type where the test fails: a literal's sort is a sealed
  standard-library primitive, the standard library writes no domain, and providing a spec makes
  no subtype. So no row drives it, and it has no switch: backed out, it is the code the gate
  passed with.
- **The module doc's first bullet** called a column of the caller evidence at any type; it now
  says at a narrower type only where the bound's domain holds every value of it.

Checked and not a finding: a part destructured from a value whose domain is written, where the
written domain does not check the field. Over `sort Bx { entity bx(v: Hue) }` with
`fill(bx(v: ?x))`, `isBx(bx(v: hb))` holds, and `viaV(?b: Bx) :- ?b <=> bx(v: ?v), isHue(?v)`
answers nothing at `bx(v: hb)`, as the query `isHue(hb)` does (measured on the CLI built before
the fix; the fix does not touch destructuring).

## S3b.4 — measured (2026-12-11)

Step 4 of the plan: the guard is the deep `check`. Measured on 7455da8f6, with the rule built in
the tree as a prototype, and changes to its cost behind switches kept out of the build.

**The check in front.** The typed-head pass puts the column type's `check` in front of the body
where it put `__domain_guard(?x, B)`: `apply_check`, with the operands of the column's own fill
(for a ground bound, the dictionary built at load where the type would be). The lowering takes that typed-head form for `check` as it does for `fill`, conform
included. A trusted call drops it with the fill: `typed_column_goal_positions` finds it by the
read's `out` and the column, as it finds the fill.

The workspace with the check alone: 13 499 / 8 / 26. No answer of the suite moved. The 8:

- **Five print the guard.** S3.5d's `countAt[X = Base]()` raises `relation_floundered(goals:
  [domain(?_, Base), domain(?_, Base)])` where it raised `[__domain_guard(?_, Base), domain(?_,
  Base)]`: `Base`'s check is its outer-type test. P7VP4's list of a woven body's goals has
  `apply_check` where it had `__domain_guard`. FHEEK's three SMT documents number an inlined
  rule's own variables two higher (`var_4` for `var_2`): the emitter names every variable of the
  inlined body, the goals it skips included, and the check in front names each column's
  dictionary before the body's own variables.
- **Three measure the cost**: YR3N7's typed list, YFD7F's typed recursion against the unchecked
  one, and 0WT09's depth of a checked state. The table below.

**Why the check costs more than the fill.** The fill's case is the clause the dispatch opens,
`fill(cons(head: ?h, tail: ?t)) :- fill_T(?h), fill(?t)`, and its own dictionary read runs as no
goal once the dispatch's marker has bound it (YR3N7). The check enters each node through its
waiting clause first, `check(?x) :- nonvar(?x), find_dictionary(…, out: ?self),
__within_requirements(checkCase(?x), …)`, and its case's read runs as a goal. A `List[T =
Product]` costs 18 steps per element in the check where it costs 10 in the fill, and nests one
level more per cell. At a call that is not trusted both walk it: 28 steps per element.

**Three changes, each behind a switch** (the prototype's, read from the environment and not
kept: A, R and B are back-out switches of `docs/measurements/077-s3b/s3b4-backouts.py` now):

- **(A) A bound value's `check` goes to its cases**, as a `fill` goes to its own. The waiting
  clause's `nonvar` is the question the lowering has just answered. An unbound value still enters
  the waiting clause, so a waiting answer prints as before.
- **(R) A derived `check` case's own read runs as no goal** once the dispatch's marker has bound
  it, as a `fill` case's does.
- **(B) A typed column whose argument is ground when its clause opens runs no fill.** The check in
  front has walked the whole value, and the fill of a ground value generates nothing. Dropped at
  the open, where a trusted column's guard and fill are dropped, by the column's positions: a
  written `apply_domain(?d, "s", Int64, ?b)` keeps its fill (S3.5e's rows ask it).

Optimized, each row's numbers. YR3N7: a query's goal `only_lp([…])` of 1, 2 and 4 products, at
`rule only_lp(?l: List[T = Product]) :- true` (the same domain written a clause per constructor:
15 / 25 / 45). A query's goal hands the plain dictionary, so the call is not trusted. YFD7F: the
typed `memT` against the unchecked `memX` at n = 200. 0WT09: the depth a state of 4 and of 8
products needs.

| | YR3N7 (per element) | YFD7F | 0WT09 |
|---|---|---|---|
| HEAD (7455da8f6) | 17 / 27 / 47 (10) | 4628 ÷ 3222 = 1.44 | 8 / 12 |
| the check alone | 40 / 68 / 124 (28) | 7238 ÷ 3225 = 2.24 | 14 / 22 |
| A | 29 / 50 / 92 (21) | 6233 ÷ 3225 = 1.93 | 8 / 12 |
| A + R | 28 / 48 / 88 (20) | 6033 ÷ 3225 = 1.87 | 8 / 12 |
| R + B | 26 / 43 / 77 (17) | 5629 ÷ 3221 = 1.75 | 14 / 22 |
| A + B | 16 / 27 / 49 (11) | 4824 ÷ 3221 = 1.50 | 8 / 12 |
| A + R + B | 15 / 25 / 45 (10) | 4624 ÷ 3221 = 1.44 | 8 / 12 |

With A and R the check costs what the fill costs, and a bound value is walked twice at a call
that is not trusted: the cost proposal 077's question 8 priced. With B too, a ground argument is
walked once, as at HEAD, and the typed list costs what the hand-written clauses cost. The rows'
bounds: YR3N7 asks 10 per element, YFD7F at most twice the unchecked walk, 0WT09 at most a level
per product; A + R fails YR3N7's alone. Unoptimized, YFD7F's row overflows the native stack
under every combination, and at HEAD too. The suite's largest binary took 124.8 s with no change
and 126.9 s with all three.

**Generating from an unbound argument.** Measured after the table with a probe row, kept out of
the build: `rule cl(?l: List[T = Hue3]) :- true`, where `Hue3` has three entities, asked `cl(?l)`
for its first 1, 10 and 40 answers.

| | 1 | 10 | 40 |
|---|---|---|---|
| HEAD | 8 | 95 | 344 |
| the check in front, every combination above | 16 | 261 | 931 |
| U, below | 6 | 71 | 255 |
| S, below | 8 | 95 | 344 |

The check waits on `?l`. The fill after the body generates each list, and the check, woken,
walks every list again: 2.7 times HEAD at 40 answers. B does not apply, since the argument is not
ground. Two more changes, each behind an opt-in switch, decide at the open by the argument:

- **(U) An argument that is an unbound variable runs no check**, and the fill generates. That
  costs less than HEAD, which woke its shallow guard once per answer. But the workspace with A,
  R, B and U fails two rows besides the three that print, and each holds what the waiting guard
  is for:
  - `wi_shed7_fillable_test::a_value_bound_after_the_body_opened_is_type_tested_first`. Over
    `rule inc(?x: Int64, ?y) :- add(?x, 1, ?y), !` and `rule b(?v, ?z) :- inc(?x, ?), ?x <=> ?v,
    ?z <=> 1`, `not(b(2.5, 1))` is definite: the guard waits on `?x`, and refuses `2.5` before
    `add` faults on it. With U, `add(2.5, 1, ?y)` runs first.
  - `wi_yfd7f_trusted_columns_test::a_part_a_branch_binds_to_another_type_is_refuted_by_the_waiting_guard`.
    `viaBranch(?p: Pair[A = Int64], ?y)` is called with `?p` unbound. Its body binds `?p` to
    `pr(a: ?v)`, and a branch binds `?v` to `2.5`. The waiting guard refutes it before the
    trusted `inc` faults on it. With U, `noBranch` is not definite.

  So U is out.
- **(S) An argument that is an unbound variable runs HEAD's shallow guard** in place of the
  check, `__domain_guard(?x, B)`. The typed-head pass installs both, and the open keeps one. It
  costs what HEAD costs, and both rows pass. They are HEAD's behavior: HEAD's guard waits on a
  field typed by a type parameter, `a` of `pr(a: A)`. A part the body binds in any other field is
  left to the fill after the body, as at HEAD. For one,
  `domain(cons(head: 5, tail: "junk"), List[T = Int64])` holds (proposal 077 §9, measured 1).

A first build of S rebuilt the guard at the open from the check's operands. It ran out of fuel:
a typed-head form for a ground bound carries the dictionary built at load where the type would
be, so the guard asked `__domain_guard(?_, Dictionary(…))`.

The same probe asked a ground value that a written `fill` admits by two clauses (`fill(da) :-
true` and `fill(?x) :- ?x <=> da()`). It is answered once in every combination: 14 steps at HEAD,
28 with A + R, 10 with B.

And a block whose own `check` refuses a value its `fill` admits, as step 1's `Own` does (its
`fill` lists `oa` and `ob`, its `check` holds for `oa`). Over `rule ownCol(?x: Own) :- true`,
`ownCol(ob)` answers once at HEAD and nothing with the check in front, in every combination. HEAD
asked the shallow guard and the `fill`. No row of the suite asks it.

The other way round, a block whose own `check` accepts a value its `fill` does not list: `sort Two`
with `ta` and `tb`, its block `rule fill(ta) :- true` and `rule check(?x) :- true`, and `rule
twoCol(?x: Two) :- true`. `twoCol(ta)` answers once everywhere. `twoCol(tb)` answers nothing at
HEAD and with both walks, and once with B: the `fill` that would refuse it is dropped. This is
the one case where B moves an answer. For every other domain the `check` and the `fill` come from
one walk of the constructors (step 1), so on a complete value they agree.

A query's typed variable generates through its fill too, behind the check. Over `rule anyL(?l) :-
true`, `anyL(?l: List[T = Hue3])` costs 11 / 98 / 347 steps at HEAD and 22 / 267 / 937 with the
check in front. S changes only a clause's open, so the prototype's query keeps the check.

**Found by the runs**, each fixed in the prototype:

- **A typed query variable** (proposal 077 §9's table: "as a typed column"). Its guard is the
  check too, `apply_check(D, ?x, T)`, through the dictionary its fill runs through, its type
  third. Five readers read a query's typed variable and its type off its guard
  (`typed_query_variable_of`). Built first with the dictionary and no type, the reader handed them
  the dictionary as the type: 25 rows failed, 24 naming the variable typed `Dictionary(…)` and one
  asserting its query is not refused.
- **A check that finds no dictionary.** Where a typed column's type is open and no citation
  passed it, the fill raises a fault (`apply_domain: the type … is open where its value … is
  filled`). The check raises it too at a bound value (`apply_check: … is checked`) and waits at
  an unbound one. Under B a check that held there would leave the value checked by nothing. No
  row reaches it.
- **A test helper read the guard.** `pattern_first_variable` (`tests/common`) took a typed
  pattern's variable from the conjunction's first argument, the guard `__domain_guard(?r, T)`,
  by its operand order. 11 rows. It reads the variable off the check now (`apply_check(D, ?r,
  T)`, or `domain(?r, T)` at a type with no domain), and an untyped pattern's off its goal's
  first argument. Read off the written goal instead, it found the variable wrapped as an instance
  where the column is a spec's (`streams(?r: List[T = Int64])` at `Stream`), which the guard
  never was.
- **The emitter's names.** It names only the variables of the goals it writes now. Two of FHEEK's
  documents are HEAD's again. The third, `own_names_run_on_across_the_worlds_of_a_document`,
  numbers `var_8` where HEAD numbered `var_11`: HEAD named three skipped fills' dictionaries
  there.

**Left by the prototype.** Without S, nothing produces `__domain_guard` any more: a typed column's
guard and a query's are the check. Its builtin, its tag in S3.5e's open-world exception, and the
step-2 refusals of a written one name a kernel test nothing builds.

**The workspace with A, R and B** and the fixes above: 13 504 / 3 / 26. The 3 print what changed:
S3.5d's residual, P7VP4's list and FHEEK's `var_8`. No answer of the suite moved, and the cost
rows hold as written.

**The workspace with A, R, B and S**: 13 506 / 2 / 26. The 2 print what changed: P7VP4's list
holds `__domain_guard` and `apply_check` both, and FHEEK's document numbers its variables
otherwise. S3.5d's residual is HEAD's again.

## S3b.4 — the plan and the questions (2026-12-11)

The build, from the prototype:

1. **The check in front.** A typed column's guard is `apply_check`, with the operands of its fill.
   The lowering takes the typed-head form for `check`. A check that finds no dictionary waits on
   an unbound value and raises the fill's fault on a bound one.
2. **The check costs what the fill costs** (A, R). A bound value's `check` goes to its cases. A
   derived `check` case's own read runs as no goal once the marker has bound it.
3. **What the open keeps** at a call that is not trusted, by the two questions below.
4. **A query's typed variable** gets the check, `apply_check(D, ?x, T)` (077 §9's table: "as a
   typed column"). With S it keeps HEAD's guard: its variable is unbound when the query starts.
5. **`__domain_guard`.** Without S nothing produces it, and it goes: its builtin, its
   registration, its tag in S3.5e's open-world exception and in the step-2 refusals, and
   `builtin_type_domain`'s guard flag. With S it stays, as an unbound argument's guard.
6. **The emitter names only what it writes**, and `pattern_first_variable` reads a typed pattern's
   variable off the goal in front of it.
7. **Rows.** The ones that print are updated, each saying why at its site. New rows drive the
   step:
   - a host's `cons(head: 5, tail: "junk")` at `List[T = Int64]` is refused in front of a body
     that would fault on `"junk"` (question 8 reasoned it; nothing ran it);
   - a goal `SortDomain[T = List[T = Product]].check(…)` at a bound list costs 10 steps per
     element, what its fill costs;
   - `ownCol(ob)` answers nothing: a block's own `check` decides at a typed column;
   - the costs of whichever of B and S is taken, with their controls.
8. **Back-outs**, one temporary switch per mechanism, each row naming the switches that fail it.
   Then the review, the gate, and the spec text: kernel-language §5.3's *Not yet* line, the
   kernel tests paragraph, the typed-head entry ("compiles to a `domain(?x, T)` goal
   PREPENDED") and the placement paragraph.

**Question 1: a ground argument (B).** Question 8 decided that a call that is not trusted runs the
`check` in front of its body and the `fill` after it. Where the argument is ground when the call
starts, the fill has nothing to generate, and it walks again what the check walked. `only_lp([…])`,
over `rule only_lp(?l: List[T = Product]) :- true`, costs 20 steps per product against HEAD's 10.
With B the open drops that fill, and it costs 10. No answer of the suite moves with B.

One thing differs beyond cost. A block that writes its own `check` beside its `fill` decides a
ground value by its `check` alone. Without B, the value must pass its `fill` too. Measured above:
`twoCol(tb)` answers once with B and nothing without it. No row has a block whose `check` admits a
value its `fill` refuses.

**Decided with the user (2026-12-11): yes, B.** A call that is not trusted skips the `fill` after
the body when its argument is complete when the call starts. A hand-written `check` included:
`twoCol(tb)` answers once. (Asked one question at a time, after a card of two questions was
closed unanswered; the user asked first whether a `fill` can give no solution.)

**Question 2: an unbound argument (S).** The check in front waits on the value. When the fill
after the body generates it, the woken check walks it again. `cl(?l)`, over `rule cl(?l: List[T =
Hue3]) :- true`, costs 931 steps for 40 lists against HEAD's 344. With S the open keeps HEAD's
shallow guard there instead: 344, and no answer of the suite moves. Dropping the check with
nothing in its place (U) fails the two rows that hold what the waiting guard is for.

What S gives up: a part the body binds, of the wrong type, where HEAD's guard does not look. As
decided, the woken check refuses it as soon as it is bound. With S, the fill after the body
refuses it, as at HEAD, and the body runs on it until then. HEAD's guard looks at the outer
constructor and at a field typed by a type parameter (`a` of `pr(a: A)`), not at `tail` of
`cons`.

**Decided with the user (2026-12-11): yes, S.** A call that is not trusted, whose argument is an
unbound variable when the call starts, runs HEAD's shallow guard in front of its body in place of
the deep `check`. A query's typed variable keeps HEAD's guard too, and `__domain_guard` stays.
Asked after the user's answer to question 1, as one question with its program; dropping the
check with nothing in its place (U) was named and not offered.

A partly bound argument keeps both under either answer, and the parts the fill generates are
walked twice.

B and S are not the one-walk form question 8 withdrew. That form split one value: its bound parts
in front, its open parts after, so the fill had to know what the check walked. B and S choose per
column, by its argument at the call, as the trust rule does. Each choice is still a body of
untyped goals:

| the argument at the call | as decided | with B and S |
|---|---|---|
| trusted | nothing | nothing |
| ground | `check`, body, `fill` | `check`, body |
| an unbound variable | `check`, body, `fill` | `__domain_guard`, body, `fill` |
| partly bound | `check`, body, `fill` | `check`, body, `fill` |

## S3b.4 — built (2026-12-11)

From the prototype, with B and S as decided. The prototype's switches are gone; each mechanism has
a back-out switch instead (below).

**The typed-head pass** (`typing::install_typed_head_domain_goals`). A column whose type has a
domain gets three goals, where it got two. In front of the body: HEAD's guard `__domain_guard(?x,
B)`, then `apply_check` with the operands of the column's fill. After the body: the fill. A type
with no domain keeps `domain(?x, B)` in front, as before.

**The open** (`resolve::untrusted_column_drops`). Both tests stand in the stored body, and the
open keeps one. `typed_column_goal_positions` finds a column's three goals by provenance and by
the variables they share, as a `TypedColumnGoals` (a column that lacks one is a fault). Then, per
column:

| the argument at the call | what runs |
|---|---|
| trusted (step 3) | nothing |
| an unbound variable | `__domain_guard`, body, `fill` |
| a value with an unbound part | `check`, body, `fill` |
| complete (ground) | `check`, body |

**A waiting answer's residual** (`waiting_clause_residual`) is opened from the stored body too, so
it held both tests. It drops what the open drops, by the same function. A trusted call is not
known there, so its column prints the goals of a call that is not trusted.

**A and R** are kept as measured: a bound value's `check` goes to its cases (`DomainEvidence::Dict`
in `lower_apply_domain`), and a derived `check` case's own read is dropped at the open
(`derived_fill_read_position`, through `is_derived_check_case_relation`).

**Taken out with the prototype.** A query's typed variable keeps HEAD's guard (decision 2), so its
`apply_check` form, `typed_query_variable_of`'s reading of it and `pattern_first_variable`'s are
gone: all three are HEAD's again. So is "a check that finds no dictionary waits on an unbound
value": with S no open keeps a `check` at an unbound argument, and the branch was dead. At a
bound value the `check` raises the fill's fault, naming itself (`apply_check: … is checked`).

**The emitter** names only the variables of the goals it writes (`anthill-smt-gen`, the inlined
clause's own variables). A variable only a goal it passes over holds takes no name.

**Rows.** `wi_v69ps_s3b4_check_in_front_test` (7):

- `pick(box(v: hb), ?n)` answers `2`. `pick`'s first clause, at `Box[T = Hue]`, cuts. HEAD's guard
  passed `box(v: hb)`, the cut committed, and the fill refuted it, too late for the second clause:
  no answer. `Hue`'s written domain leaves `hb` out.
- `many(box(v: hb), ?n, ?m)` costs what `few` costs: neither body runs. `many`'s body enumerates
  a hundred answers.
- `ownCol(ob)` answers nothing: `Own`'s own `check` decides in front. `ownCol(?x)` answers `oa`
  and `ob`: the column generates with the block's `fill` (review finding 1, kept).
- `twoCol(tb)` answers once: no fill after the `check` (decision 1). `twoCol(?x)` answers `ta`.
- `cl([?a, h2])` answers three times: a value with an unbound part keeps its fill.
- `cl(?l)` costs what the query `anyL(?l: List[T = Hue3])` costs, but for a constant, to 1, 10
  and 40 answers: 8 / 95 / 344 and 11 / 98 / 347, HEAD's numbers. Both run the guard and the fill.
- `late(?x)`, over `rule late(?x: Hue3) :- nonvar(?x)`, is one waiting answer, and its residual
  is `__domain_guard(?x, Hue3), nonvar(?x), apply_domain(…)`: the open's drops at an unbound
  argument, made again where the residual opens the clause's body (written after the back-out
  run, which found no row that failed under W).

YR3N7 has a row of its own for a `check` written as a goal, `only_lpc(?l) :- SortDomain[T =
List[T = Product]].check(?l)`: 10 steps per element, what the fill costs. It was an assertion of
the cost row first, and was split out: under A and R that row's typed list failed first and hid
it. P7VP4's list of a woven body's goals holds `apply_check`. FHEEK's `own_names_run_on_across_the_worlds_of_a_document` numbers
`?c` `var_8`, not `var_11`. HEAD's numbering of `two`'s first clause named five variables of its
own: `?b`, its `PartialOrd` dictionary, its column's dictionary, and two variables that only the
reads at the clause's end hold. Now it names the first two. Measured with a probe of the emitter's
names, not kept.

**Not built: the plan's row of a host's `cons(head: 5, tail: "junk")`.** No typed entry hands such
a value to a column. A query is typed as a rule body is, and refuses it where it enters (YFD7F's
`a_query_argument_is_checked_where_it_enters`, 077 S3.5c item 6). A clause refuses it at load, and
an operation's parameter hands it trusted. What the `check` catches and the guard does not is a
value its type admits and a written domain leaves out: `pick`, `many`, `ownCol`.

### S3b.4 — back-outs (MEASURED 2026-12-11)

One temporary switch per mechanism (`docs/measurements/077-s3b/s3b4-backouts.py`, run by
`s3b4-backouts.sh`), optimized. Each ran `wi_tests` and `anthill-core`'s unit tests; N, the
emitter's, ran `anthill-cli`'s `cli_tests` and `anthill-smt-gen`'s tests. With the switches
compiled in and none set, everything passed: 10 738 and 718, 335 and the SMT tests. Three rows
were written after that run: the `check` written as a goal (split out of YR3N7's cost row, where
the typed list's assertion failed first and hid it), the waiting answer, and the generation half
of the `ownCol` and `twoCol` rows. They were measured under every switch, the run narrowed to the
step's rows and YR3N7's (`S3B4_FILTER`).

| switch | backs out | fails |
|---|---|---|
| K | step 4: a call that is not trusted runs the guard and the fill, whatever its argument | `a_value_its_domain_leaves_out_is_refused_before_the_body` (`pick(box(v: hb), ?n)` answers nothing), `the_body_does_not_run_on_a_value_its_domain_leaves_out`, `a_blocks_own_check_is_the_test_in_front` (`ownCol(ob)` holds), `a_complete_value_runs_no_fill` (`twoCol(tb)` does not) |
| B | a complete argument keeps its fill | `a_complete_value_runs_no_fill`; YR3N7's `a_checked_list_costs_what_a_clause_per_constructor_costs` (20 per element) |
| G | an argument with an unbound part runs no fill | `a_value_with_an_unbound_part_keeps_its_fill` (one answer, `?a` not generated); SHED7's `the_second_column_pins_the_first_columns_element` and `the_split_first_solver_finishes` (one answer each, its cell not generated) |
| S | an unbound argument runs the `check` | `an_unbound_argument_runs_the_guard_in_front` (`cl` 16 / 261 / 931 against the query's 11 / 98 / 347); `a_waiting_answer_prints_the_test_the_clause_runs` (the `check` in place of the guard); `a_blocks_own_check_is_the_test_in_front` (`ownCol(?x)` answers `oa` alone); S3.5d's `its_fill_generates_nothing_as_an_infinite_primitives_does` (the flounder holds `domain(?_, Base)` twice) |
| A | a bound value's `check` enters the waiting clause | YR3N7's two cost rows (17 per element); 0WT09's `a_typed_columns_check_is_as_deep_as_its_value` (14 for four products, 22 for eight) |
| R | a derived `check` case's own read runs as a goal | YR3N7's two cost rows (11 per element) |
| T | a trusted call runs its column's `check` | YR3N7's `a_checked_list_costs_what_a_clause_per_constructor_costs`, its trusted half (10 per element); YFD7F's `a_typed_recursion_on_its_own_tail_is_linear` and `an_inferred_column_with_a_variable_is_linear` (quadratic: `memT` 10 099 / 37 674 / 145 324 at n = 50 / 100 / 200) |
| W | a waiting answer's residual prints both tests | `a_waiting_answer_prints_the_test_the_clause_runs` |
| N | the emitter names the variables of every goal | FHEEK's three documents: `apart`'s `?y` is `var_4` (not `var_2`), `sorted`'s `?b` is not `var_7`, and `many`'s `?b` and `?c` are `var_7` and `var_12` |

**Passing under every switch, by design:** P7VP4's list of a woven body's goals, which is the
stored body's: the switches change what the open runs. No row asks whether a query's typed
variable runs the guard on its own; `an_unbound_argument_runs_the_guard_in_front` compares the
column's cost with the query's, so a query that ran the `check` would fail it (the prototype's
did: 22 / 267 / 937).

### S3b.4 — reviewed (/code-review high, 2026-12-11)

Six findings, on the diff with the back-out switches taken out.

1. **A block's own `check` and its `fill` answer apart.** Over `Own` (its `fill` lists `oa` and
   `ob`, its `check` holds `oa`) and `rule ownCol(?x: Own) :- true`, `ownCol(?x)` answers `oa` and
   `ob`, and `ownCol(ob)` answers nothing. Over `Two` (its `fill` lists `ta`, its `check` holds
   every `Two`), `twoCol(?x)` answers `ta` and `twoCol(tb)` holds. Measured on the CLI. At the last
   commit the `fill` decided both ways: `ownCol(ob)` held and `twoCol(tb)` did not. It comes of the
   two decisions together: a given value is tested by the `check` alone (B), and an unbound one is
   generated by the `fill` behind the guard (S). **Decided with the user (2026-12-11): "yes",
   keep it.** The spec says that a typed column tests a given value with the block's `check` and
   generates with its `fill`, so the two should agree. Not taken: a column whose type reaches a
   block with its own `check` runs that `check` on a generated value too, which needs a test of
   which types reach such a block, as step 3's trust rule has, and walks each generated value
   again.
2. **An open-type `check` faults in front of the body**, where the fill faulted only after a body
   that held. No change: the fault is a generator's (a typed column's type is open where no
   citation passed it), and raising it before the body is the loud error the project prefers. No
   row reaches it.
3. **The open looks a clause's typed columns up at every open**, with its length assertion, where
   it did only for a clause handed a trusted slot. No change: once per rule per query, as the
   neighbouring caches are, and the prototype measured no cost in the suite (124.8 s against
   126.9 s for its largest binary). The gate runs the assertion over every opened clause.
4. **A bound value's `check` goes to its cases with the `fill`'s read count.** No change: the
   derivation hands a derived domain's cases exactly that count (`emit_check_wait` is given the
   `fill`'s `reads`), and a written domain's count is scanned at the call (`fill_goal`). A comment
   says so at the dispatch.
5. **A waiting answer's residual does not see trust** (pre-existing): a trusted column's residual
   prints the goals of a call that is not trusted, as it printed the guard and the fill before.
   Kept, as recorded under "built".
6. **The rows' back-out statements** were written before the back-out run. Each is stated as
   measured now (the back-outs, above).

### S3b.4 — gate (2026-12-11)

`scripts/test.sh` 13 515 / 0 / 26: eight more than step 3's 13 507, the seven rows of
`wi_v69ps_s3b4_check_in_front_test` and YR3N7's row split out of its cost row. `scripts/families.sh`
green, no verdict moved. `ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p
anthill-core` 12 420 / 0 / 9, the recipe observed `TWO-STEP`. No stdlib file changed, so scaland
was not run.

### S3b.4 — the spec text (agreed with the user 2026-12-11, "Apply as shown"; applied)

Four places in kernel-language §5.3, each applied as written here. The kernel-tests paragraph
stays as it is: with S the kernel still builds `__domain_guard`, as a typed column's guard and a
query's.

**1. The *Not yet* line** after `check`'s paragraphs. Old:

> *Not yet*: a typed column's guard is the conformance check, not `check`.

New:

> **A typed column's tests** (proposal 077 §9, question 8).
> A column whose type has a domain has two tests in front of the body: the conformance guard and the type's `check`.
> Its `fill` stands after the body.
> A call runs what its argument needs, when the clause opens:
>
> - An unbound argument runs the guard and the `fill`. The guard waits, and the `fill` generates.
> - A complete argument runs the `check` alone. A `fill` would walk the value again.
> - An argument with an unbound part runs the `check` and the `fill`. The `fill` generates the unbound parts.
> - A trusted call runs none of the three (below).
>
> So `p(box(v: hb))` over `rule p(?b: Box[T = Hue]) :- body` is refused before `body` runs, where `Hue`'s domain leaves `hb` out.
> The guard alone would not refuse it: `hb` is a `Hue`.
> A typed column tests a value it is given with its type's `check`, and generates a value with its `fill`.
> A block's own `check` and `fill` should agree.
> Where they do not, the column answers by them: where `Two`'s `check` holds every `Two` and its `fill` lists `ta`, `rule q(?x: Two) :- true` holds of `tb`, and `q(?x)` answers `ta` alone.
> A query's typed variable runs the guard and the `fill`.

**2. The placement paragraph.** Old:

> **The generated goal is APPENDED, where §2's conformance guard is prepended**,
> and the two placements are not interchangeable: a generator ahead of the written
> body enumerates a recursive type forever before the body can prune it. The
> conformance guard stays, and is what a sort with no domain has.

New:

> **The generated goal is APPENDED, where the tests are prepended**,
> and the two placements are not interchangeable: a generator ahead of the written
> body enumerates a recursive type forever before the body can prune it. A test
> generates nothing, so it can stand in front. The
> conformance guard stays, and is what a sort with no domain has.

**3. The trust paragraph** (WI-20261124-YFD7F). Old: "and the callee then runs neither the
column's guard nor its fill." New: "and the callee then runs neither the column's tests nor its
fill."

**4. The typed-head entry** (WI-742), which says the annotation compiles to a `domain(?x, T)` goal
prepended to the body. A sentence at the end of its first paragraph:

> A type with a domain gets more: its `check` in front, and its `fill` after the body (*A typed column's tests*, §5.3).

## S3b.5 — measured (2026-12-11)

Step 5 of the plan: a column that checks and does not generate (YFD7F's S4). Measured on
b3701b120, with the rule built in the tree as a prototype behind a switch, `ANTHILL_S3B5`
(`docs/measurements/077-s3b/s3b5-probe.patch`; the runs `s3b5-runs.sh`, the census
`s3b5-census.py`).

**The prototype.** `install_inferred_column_bounds` gives an unwritten head column the type the
typer infers for it when that type has no variable, is a sort with constructors, and has a
dictionary route for its `SortDomain`. Such a column is CHECK-ONLY: the typed-head pass puts the
type's `check` in front of the body (`apply_check`, with the operands the column's fill would
have) and the column's dictionary read after it, and no guard and no fill. A trusted call drops
the check. The switch says what the check does where the caller hands an unbound argument:

- **W**: the check runs, and waits until the body binds the value. Every value the clause answers
  is checked.
- **N**: the check is dropped at the open. Only a value the caller hands in, complete or in part,
  is checked.

Unset, the prototype builds no check-only column and writes the census.

**The census** (the run with the switch unset): the unwritten head columns whose inferred type has
no variable, by distinct site.

| the inferred type | sites | in the stdlib | tests |
|---|---|---|---|
| a sort with constructors, a derived domain | 553 | 30 | 1343 |
| a sort with constructors, a written domain | 13 | 0 | 14 |
| a sort with constructors whose bound is not fillable | 34 | 5 | 38 |
| a sort with no dictionary route (a bare `Box`, `Option[T = ?T]`) | 6 | 1 | 5 |
| a type with no `SortDomain` | 210 | 39 | 960 |
| `Bool` | 147 | 0 | 136 |
| a primitive (its check is the outer-type test) | 3650 | 82 | 2928 |
| a tuple | 30 | 0 | 52 |
| other | 15 | 0 | 40 |

The first two kinds are check-only in the prototype: 566 sites, 30 in the stdlib, among them
`TotalFloat`'s `eq` and the realization's `realizes_effect` and `effect_map_entry`. The census
writes a line in several writes, so about 56 of its 116 566 lines interleave and are not counted.

**Found by the runs**, each fixed in the prototype:

- **Trust.** Step 3's evidence counts a column the typed-head pass gave a read. A check-only column
  has one, so its callee was trusted and dropped its `fill`, and nothing generated the value.
  DAPCN's S3.3 and S3.5 rows and SHED7's `the_second_column_pins_the_first_columns_element`
  answered one conditional `[?_]` where they generated three colours. Under N, WI-742's
  `typed_hits(?v) :- src(?v), ok(?v)` answered `thing(n: 1)` as a `Colour`. Counting no
  check-only column as evidence made YFD7F's two linear rows quadratic: `memX`'s recursion on its
  tail checked each tail again. The fix kept: a check-only column is evidence for a check-only
  callee column only, which has no `fill` to drop.
- **The SMT emitter** reads a clause's typed head variables (`ProgramClause::type_bounds`) and
  refused a check-only bound it has no SMT sort for: 6 rows of smt-gen, FHEEK and KF2SD. A
  check-only bound is left out of `ProgramClause::type_bounds`.

**The workspace**, with both fixes:

| | passed / failed / ignored |
|---|---|
| switch unset | 13 515 / 0 / 26, HEAD's |
| W | 13 503 / 12 / 26 |
| N | 13 511 / 4 / 26 |

**Moved in both modes (4):**

- **8RJK8, two rows.** Their helper `rewritten_body_goal` takes the opened body's one goal, and
  `q1(?r) :- ?r <=> pick(1)` has three now: the check, the goal and the read.
- **YR3N7's `a_check_written_as_a_goal_costs_what_a_clause_per_constructor_costs`.** `only_lpc(?l)
  :- SortDomain[T = List[T = Product]].check(?l)` types `?l` by its written check, so the column's
  check runs in front of it: 20 steps per element where 10.
- **S3.4's `a_later_load_that_makes_a_relation_one_of_no_type_loads_over_a_woven_clause`
  panics** in `bind_citation_reads`: "a citation marker carries one slot per position of its
  relation's layout". The later load's `rule kw([1], ?b) :- ?b <=> ["r"]` gets a read, and
  `kwAt`'s marker, woven by the first load, has no slot for it. HEAD panics the same way when that
  clause writes the type, `?b: List[T = String]` (MEASURED with the switch unset). The layout is
  read off the relation at the open (`requirement_read_counts`), and the slots off the marker. So
  the panic is HEAD's; step 5 makes it reachable without a written type.

**Moved under W only (8)**, in three groups. Each test asks with an unbound argument, so N runs no
check there.

- **A value outside a written domain is dropped.** V69PS's
  `a_sortdomain_blocks_fill_is_its_carriers_domain`: `Colour`'s block lists `red` and `green`, and
  the carrier's own `rule fill(?x) :- ?x <=> blue()` answers nothing where it answered `blue`.
- **A value the body builds outside its type is dropped.**
  - YR3N7's `the_controls_refuse_and_bind_as_before`: `rule mk3(?s) :- h3(?e), ?s <=> S(products:
    [?e])`, over `fact h3(1)` and `fact h3(Product(1, 2))`, answers `S(products: [Product(1,
    2)])` alone where it answered both.
  - A fact that names a constructor its namespace does not import holds the bare name. 80259's
    row says of it: "the defect is the fact, which is not held to its field's type where it is
    loaded". 80259's `col(?c) :- item(c: ?c, n: ?n)` drops the name `red`, so `go()` answers 0
    where it answered 7. cpp-gen's WI-760 and WI-774 rows lose `MutRef` from `realizes_effect`:
    their facts name `MutRef` without importing it. With `ReceiverForm.{SharedRef, MutRef}`
    imported, W answers `MutRef` (MEASURED by the CLI).
- **An answer with an open part turns conditional.** The check waits on the open part, and
  nothing binds it. CZJ2N's `data_slot(?t) :- ?t <=> account` answers the pattern `account(id: ?,
  name: ?)`, VNWAW's `slotVd(?t) :- ?t <=> zzvd.inner.acct` the pattern `acct(n: ?)`, and DEY66's
  `value(?r)` the list `cons(head: 9, tail: ?_)`.

**A small program** (`s3b5-probe.anthill`): `Hue` has `hr`, `hg` and `hb`, and its written domain
lists `hr` and `hg`.

```anthill
fact pal(hr)
fact pal(hb)
rule anyHue(?h) :- pal(?h)
rule boxed(?b) :- ?b <=> box(v: hb)
rule takesBox(?b) :- ?b <=> box(v: ?h), pal(?h)
rule firstX(?x, ?l) :- ?l <=> cons(head: ?x, tail: ?), ?x <=> 5
```

| query | switch unset | W | N |
|---|---|---|---|
| `anyHue(?h)` | `hr`, `hb` | `hr` | `hr`, `hb` |
| `anyHue(hb)` | true | no | no |
| `boxed(?b)` | `box(v: hb)` | none | `box(v: hb)` |
| `takesBox(box(v: hb))` | true | no | no |
| `firstX(?x, [5, 6])` | 5 | 5 | 5 |

Under N a relation refuses a value it answers: `anyHue(?h)` answers `hb`, and `anyHue(hb)` is
refused.

**Row 1's junk, handed in by a host** (`s3b5-host-junk-probe.rs`, a probe row kept out of the
build). `operation junk() -> List[T = Int64]` is bound to a host function that returns
`cons(head: 5, tail: "junk")`. The typer types `memX`'s `?l` at `List[T = Int64]`:

```anthill
rule memX(?x: Int64, ?l) :- (?l <=> cons(head: ?x, tail: ?)) | (?l <=> cons(head: ?, tail: ?t), memX(?x, ?t))
```

| goal | switch unset | W | N |
|---|---|---|---|
| the query `memX(5, Src.junk())` | 1 | 0 | 0 |
| `viaVar(?n) :- ?l <=> Src.junk(), memX(5, ?l), ?n <=> 1` | 1 | 0 | 0 |
| `viaRule(?n) :- memX(5, Src.junk()), ?n <=> 1` | 1 | 1 | 1 |
| the query `memU(5, Src.junk())`, `memX` with both columns untyped | 0 | 0 | 0 |
| the query `memX(5, [5, 6])` | 1 | 1 | 1 |

`viaRule`'s call is trusted (step 3: a call with no variable, of an operation with no type
parameter that declares no effect), so `memX` runs no check there. `memU`'s `?l` is typed `List[T
= ?A]`, with a variable, and HEAD already gives it the guard and the fill.

**Cost.** The suite's largest binary, `wi_tests`: 128.5 s with the switch unset, 128.3 s under W,
123.1 s under N. anthill-todo's `cmd_tests`: 97 s in each. YFD7F's linear rows hold in both
modes. YFD7F's measure of the full bound, guard and fill, took anthill-core from about 260 s to
1231 s.

## S3b.5 — the plan and the questions (2026-12-11)

- **What the check does where the caller hands an unbound argument.** W: it waits until the body
  binds the value, and checks it, so a relation never answers a value it would refuse. N: it is
  dropped, and only a value the caller hands in is checked; `anyHue(?h)` answers `hb` and
  `anyHue(hb)` refuses it, and a check-only callee trusted by a check-only caller relies on a
  check the caller did not run. **DECIDED (user, 2026-12-11): W.** The 8 rows W alone moves are
  pinned again with what they answer now, each with its reason at its site.
- **A clause loaded after a woven citation.** The layout a citation's slots follow is the
  relation's clauses in load order, read at the open. A later load's clause with a read comes
  after every clause the citation was woven for, and the marker carries no slot for it. MEASURED
  in the prototype: such a clause finds its own dictionaries, as a read nothing was routed to does.
  S3.4's row answers `["a"]`, `["r"]` and `nil`, as one load of both does, and so does its clause
  with the type written, `?b: List[T = String]`, which panics at HEAD. Taken without a question:
  the S3.4 review decided this later load loads (the user, 2026-12-05), and the spec says nothing
  of a woven citation over a later load. Refusing it would refuse a load that loads at HEAD.

The build, from the prototype:

1. **Check-only columns.** An unwritten head column whose inferred type has no variable, is a sort
   with constructors, has a fillable bound and has a dictionary route for its `SortDomain` gets
   that type as its bound, marked check-only on its clause. A type with no route or no fill gets
   nothing, as at HEAD (40 sites of the census), and so does a primitive, `Bool`, a tuple and a type
   with no `SortDomain` (4 037 sites; the last is step 6's).
2. **The typed-head pass** gives a check-only column the type's `check` in front of the body, with
   the operands its fill would have, and its dictionary read after the body: no guard, no fill.
3. **The open.** A trusted check-only column drops its check. Untrusted, it keeps it, and at an
   unbound value the check waits (W).
4. **Trust.** A check-only column is evidence for a check-only callee column only: a callee with a
   `fill` keeps it.
5. **The SMT emitter** reads no check-only bound (`ProgramClause::type_bounds` leaves it out).
6. **A clause loaded after a woven citation** finds its own dictionaries.
7. **Rows.** New: row 1's junk from a host, W's answers over a written domain (`anyHue`), nothing
   generates (an open tail answers once, conditional), a later load's clause with a written type
   over a woven citation. Pinned again: the 8 rows W moves, each with its reason; 8RJK8's helper
   reads the body's own goal; YR3N7's cost row asks its check from a nullary relation, as `i1`
   asks the hand-written clauses; cpp-gen's two fixtures import the constructors they name.

## S3b.5 — built (2026-12-11)

From the prototype, with W as decided. The prototype's switches are gone (its patch is kept,
`docs/measurements/077-s3b/s3b5-probe.patch`); each mechanism has a back-out switch instead
(below).

**The mark** (`RuleEntry::check_only_bounds`). A check-only column has a bound in `type_bounds`, as
a written one does, and its De Bruijn index in `check_only_bounds` too. The rule typer marks it
(`KnowledgeBase::mark_check_only_bounds`, which asserts each slot has a bound), and the readers ask
`is_check_only_bound`. A writer of the bounds only prepends frame variables, which moves no De
Bruijn index, so the mark stays valid (`extend_rule_frame_with_bounds` asserts so in a debug
build). `deep_clone` copies it.

**The rule typer** (`typing::install_inferred_column_bounds`). A column whose inferred type has no
variable is given that type as its bound, marked check-only, where the type is a sort with
constructors, its bound is fillable and its `SortDomain` has a dictionary route
(`check_only_column_type`, through `ground_domain_route`, which `ground_domain_dictionary` now
calls too). Any other such column gets nothing, as at HEAD.

**The typed-head pass** (`typing::install_typed_head_domain_goals`). A check-only column gets the
type's `check` in front of the body, with the operands its fill would have, and its dictionary read
after the body. It gets no guard and no fill. A check-only column whose type has no domain is a
fault: the rule typer asked.

**The open** (`resolve::untrusted_column_drops`). `typed_column_goal_positions` finds a column's
goals as a `TypedColumnGoals { read, tests }`, where `tests` is `ColumnTests::Filled { guard, check,
fill }` or `ColumnTests::CheckOnly { check }`. A column whose goals do not match its mark is a
fault. A check-only column that is not trusted drops nothing, so its check runs whatever its
argument (W). A trusted one drops its check.

**Trust** (`typing::trusted_columns`). A goal's evidence is a `GoalEvidence { filled, checked }`.
`filled` is HEAD's: what the clause's columns with a fill establish. `checked` adds its check-only
columns. A callee's check-only column reads `checked`, and a column with a fill reads `filled`
(`GoalEvidence::for_column`). `checked` is a second fixpoint along the path only where the clause
has a check-only column.

**The SMT emitter** reads no check-only bound: `ProgramClause::type_bounds` leaves them out. The
emitter declares a variable's sort from what the clause writes.

**A clause loaded after a woven citation** (`resolve::bind_citation_reads`). Where the clause's
reads lie past the marker's slots, it comes after every clause the citation was woven for, and its
reads find their own dictionaries.

**MEASURED** (2026-12-11, the whole workspace, before the rows): 13 504 passed, 12 failed, 26
ignored. The 12 are the 11 rows W moves (8 under W alone, and 3 under W and N) and RAH0Z's guard,
which names the probe's host registration.

### S3b.5 — back-outs (MEASURED 2026-12-11)

`docs/measurements/077-s3b/s3b5-backouts.py` puts seven switches in the tree, each read from
`ANTHILL_S3B5_OUT`, and `s3b5-backouts.sh` runs `anthill-core`'s unit tests and `wi_tests` under
each, optimized; S and the control run `anthill-cli`'s `cli_tests` and `anthill-smt-gen`'s tests
too. G fills every check-only column, as YFD7F measured the full bound (anthill-core over 1 200
s), so it runs step 5's own rows alone. The switches are out of the tree again.

| switch | what it backs out | rows that fail |
|---|---|---|
| none | nothing: the switches compiled in, none set | 0, of 718 unit, 10 745 `wi_tests`, 335 `cli_tests`, 133 smt-gen |
| C | no check-only column, as before step 5 | 8: step 5's `a_clause_answers_no_value_its_columns_type_refuses`, `a_check_only_column_generates_nothing` and `a_list_a_host_hands_in_is_checked_where_it_enters`; 80259, CZJ2N, DEY66, VNWAW, YR3N7's controls |
| N | the check dropped at an unbound argument | 7: C's, but the host's junk list, which is handed in bound |
| G | a check-only column filled as well: guard, check and fill | 1: `a_check_only_column_generates_nothing` |
| E | a check-only column is evidence for every callee column | 6: `a_check_only_caller_is_no_evidence_for_a_callee_that_fills`; ATVC1's last repair, DAPCN S3.3's row 2, DAPCN S3.5's guarded column, SHED7's tie, S3b.3's control `anyBox` |
| X | a check-only column is evidence for no callee column | 2: YFD7F's `a_list_column_the_clause_does_not_type_is_linear` and `a_typed_recursion_on_its_own_tail_is_linear` |
| L | a later load's clause looks its reads up in the woven citation's slots | 2: S3.4's two later-load rows (the open panics) |
| S | the SMT emitter reads a check-only bound | 6: smt-gen's cross-namespace rows (2), FHEEK (2) and KF2SD (2) in `cli_tests` |

Each row says at its site which switches fail it. Passing under every switch, by design: 8RJK8's
two rows (the helper reads the body's own `<=>`), YR3N7's cost row (its checks are asked from
nullary relations), the provision row (`green` is in the domain), cpp-gen's two fixtures (they
import the constructors they name), and the twins and controls of step 5's rows.

### S3b.5 — reviewed (/code-review high, 2026-12-11)

Five findings, all minor; four fixed, one measured and needing no change:

- `install_inferred_column_bounds`' doc said a concrete type "would change no answer" with a
  check. It now says such a type gives a check-only column. Fixed.
- A sort whose `SortDomain` route does not build gets no check, silently. That is HEAD's and the
  plan's (step 6's); the site now says so, and names the census. Fixed.
- `check_only_column_type` reads the bound undealiased, and the weaving dealiases it. MEASURED, no
  change: a column inferred through an alias is checked (`sort Tint = Hue`, `entity item(c:
  Tint)`, `rule direct(?h) :- item(c: ?h)` answers `hr` alone over `hr` and `hb`), and a type
  that is no alias reads the same either way, so the weaving's assert cannot fire.
- `program_clause` decided `frame_type_params` on the bounds before it left the check-only ones
  out. It decides on those it hands. Fixed.
- A garbled comment at the open's trusted drop. Fixed.

### S3b.5 — gate (2026-12-11)

After the review's fixes: `scripts/test.sh`, the whole workspace, 13 520 passed, 0 failed, 26
ignored (step 4's 13 515, and step 5's five new rows); `scripts/families.sh` green, every family
run (8 465 programs) and no verdict moved; the two-step control (`ANTHILL_TEST_OPT=2
ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p anthill-core`), 12 425 passed, 0 failed, 9
ignored (step 4's 12 420, and the five). No stdlib file changed, so scaland is not run.

### S3b.5 — the spec text (agreed with the user 2026-12-11, "Yes"; applied)

**§5.3, *A typed column's tests*,** after "A query's typed variable runs the guard and the `fill`.":

> A column the clause writes no type on has the type the clause's typing gives it (§8.1).
> If that type has no variable, is a sort with constructors and has a domain, the column runs the
> `check` alone.
> It has no guard and no `fill`, so it generates no value.
> The `check` runs whatever the argument.
> At an unbound argument it waits until the body binds the value.
> So the clause answers no value the type's domain leaves out.
> Over `fact pal(hr)` and `fact pal(hb)`, `rule anyHue(?h) :- pal(?h)` answers `hr` alone, where
> `Hue`'s domain lists `hr` and `hg`.
> `rule openHues(?l) :- ?l <=> cons(head: hr, tail: ?)` answers once: the tail stays open, and the
> `check` waits on it.
> A value from outside is checked where it enters.
> Where a host's `junk()` returns `cons(head: 5, tail: "junk")`, `memX(5, junk())` is refuted, over
> `rule memX(?x: Int64, ?l) :- …`.
> At any other type with no variable the column has no test: an inferred `Bool`, `Int64` or tuple
> holds what the body binds.

**§5.3, the trust rule,** after the paragraph that ends "`isHue(hb)` is refuted where `Hue`'s
domain lists `hr` and `hg`, though `hb` is a `Hue`.":

> A column of the caller that checks and does not fill is evidence too, with its parts and its
> binders as above.
> It is evidence only for a callee's column that does not fill either.
> A callee's column with a `fill` is not trusted on it: trusted, it would drop its `fill`, and
> nothing would generate the value.
> `rule viaColours(?x) :- colours(?x)`, over `rule colours(?x: Colour) :- true`, answers the three
> colours.

and after "`memT(?x: Int64, ?l: List[T = Int64])`'s recursion on its own tail walks the list once:
n steps where it took n².":

> So does `memX(?x: Int64, ?l)`'s, whose `?l` checks and does not fill.

**§8.1,** the sentence "… and a column the body types at a data sort with a variable in it is given
that type as its bound, with the check a written one gets." gains a parenthesis before its period:

> (a column it types at a sort with no variable is only checked, *A typed column's tests*, §5.3)

## S3b.6 — measured (2026-12-11)

Step 6 of the plan: a `SortDomain` for every type (question 9). Measured on 41763b318.

**The census** (`docs/measurements/077-s3b/s3b6-census-probe.patch`, its reader `s3b6-census.py`):
the places a type with no `SortDomain` meets a typed column, a query's typed variable, a written
`SortDomain` bracket, a `requires SortDomain[T = X]`, or an unwritten column whose inferred type
has no variable. One run over the whole workspace: 13 520 passed, 0 failed, 26 ignored, as at
41763b318, so the probe moves no answer. A site counts once.

Written typed columns, each with the waiting `domain(?x, T)` as its only goal: 50 sites, all in
tests.

| the type | sites | tests |
|---|---:|---:|
| an interface type: `Sp` (9), `Stream` (3), `Map[K = String, V = Int64]` (2), `Bag` (2), `Leaf`, `Cap[P = Int64]` | 18 | 19 |
| a function type: `(Int64) -> Int64`, `Function[E = {Error}, A = Int64, B = Int64]`, `(Summable) -> Int64` | 7 | 4 |
| a sort with constructors whose argument has no domain: `List[T = Summable]`, `List[T = () -> ?]`, `List[T = some]`, `List[T = v.T]`, `Wrap[T = T]` at the sort's own parameter | 7 | 6 |
| a spec (`Ticker`, `Marker`, `Eqq`, `Ord`, `Summable`, `Sizer`), each a row of 074 stage 3's refusal | 6 | 5 |
| a constructor written as a type: `buf[]`, `buf[T = Int64]`, `some[T = Int64]`, `none[]` | 5 | 2 |
| a sort whose domain was declined: `Holder` (a field with no domain), `Box2[R = {Clock}]` | 2 | 3 |
| a type projection: `List[T = ?].N`, `Buf[T = ?, N = ?].N` | 2 | 2 |
| an abstract sort with a parameter and no operation: `Marker` | 1 | 1 |
| a name that names nothing, each a row of a refusal | 2 | 2 |

Elsewhere:
- **A query's typed variable:** 2 sites, `?x: Sp` (3 tests) and `?x: Holder[]`.
- **A written `SortDomain` bracket refused**, "no provider answers": 3 sites, each a row of the
  refusal: at an arrow, at `Marker[T = Int64]`, at `Summable[T = Int64]`.
- **A `requires SortDomain[T = X]` refused:** 5 sites, each a row of "has none": S3.5d's `KV[K =
  Int64]`, `Mon` and `Ticker`, its later load that gives `Base` an operation, and HWD8A's tuple
  holding an arrow.
- **An unwritten column whose inferred type has no variable and gets no check** (step 5 checks a
  sort with constructors only): `Bool` 147 sites; the primitives 3 672; `Type` 103,
  `NodeOccurrence` 35, `Symbol` 30, `Sp` 15 and five more sorts with values of their own, 191
  (39 in the stdlib, its reflect relations); a tuple 28; a function type 15; a sort whose domain
  was declined 24 (5 in the stdlib); an interface type, `Map`, `Stream`, `Set`, `Cell`, 18.

**Today, by kind** (the debug CLI, `rustland/target/s3b6/probes/`, not kept):
- `requires SortDomain[T = X]` holds at a tuple and at a sort with no constructors and no
  parameter (`Base`), and is refused at a function type ("a STRUCTURAL FORMER"), at an abstract
  sort with a parameter (`Marker[T = Int64]`), at an opaque sort (`sort Handle = ?`), at a spec and
  at a constructor written as a type. The refusal's repair still names a witness sort, which
  S3.1 refuses.
- **An interface type answers nothing for a provider's value**, as the ticket recorded on
  eee2ed315: over `rule inSet(?s: Set[T = Int64]) :- true`, `rule viaSet(?n) :- inSet(s12()), ?n
  <=> 1` answers no solutions, where `s12()` is a `HashSet[T = Int64]`; the same value at
  `inHash(?s: HashSet[T = Int64])` answers. A rule whose body reads a fact of a provider's value
  and passes it to an interface column answers nothing either: the call passes
  `Instance(Dictionary(impl: MyBag), ?b)`, which no fact holds.
- `HashSet` has no domain: its field `m` is a `Map`, which has none.

**Prototype A** (`s3b6-probe.patch`, switch `ANTHILL_S3B6=A`): every sort with no constructors
that is neither an interface type nor a spec gets the outer-type test as its `check` and its
`fill`, a sort with type parameters too, tested at the bare sort (`domain(?x, Marker)`); an arrow
answers `Function`'s entry. Measured on the debug CLI (`rustland/target/s3b6/probes/`, not kept):
- A column at `Marker[T = Int64]` or `(Int64) -> Int64` is a column with a domain: guard, `check`,
  `fill` and read, through `Dictionary(impl: Marker)` and `Dictionary(impl: Arrow)`. `requires
  SortDomain[T = Marker[T = Int64]]` holds; at an arrow, an opaque sort and a constructor written
  as a type it is still refused.
- **The test at the bare sort lets a value of another instance through.** Over

  ```anthill
  sort STag
    entity stag(s: String)
    requires Marker[T = String]
  end
  fact markers(tag(n: 1))           -- a Marker[T = Int64]
  fact markers(stag(s: "a"))        -- a Marker[T = String]
  rule pass(?m) :- markers(?m), anyMarked(?m)    -- anyMarked(?m: Marker[T = Int64]) :- true
  ```

  `pass(?m)` answers `tag(n: 1)` today, and `tag(n: 1)` and `stag(s: "a")` under A: the call
  hands a complete argument, so only `check` runs (step 4), and `check` asks `Marker` alone.
  `SortDomain[T = Marker[T = Int64]].check(stag(s: "a"))` answers 1 for the same reason. The
  value holds no `T`, so no walk of it can tell: the check must compare the type the value's
  sort gives `Marker` (`String`) with the column's (`Int64`), and so must know `Int64`.
  `Dictionary(impl: Marker)` does not name it. With the test at `Marker[T = ?T]` instead, `?T`
  is a variable of the clause nothing binds, and `anyMarked(tag(n: 1))` answers nothing.
- **A function value passes no function-typed column's test, today and under A.** Over `rule
  fn(?f: (Int64) -> Int64) :- true` and `operation inc(x: Int64) -> Int64 = x + 1`, `fn(inc)`,
  `?f <=> inc, fn(?f)` and `?f <=> mkF(), fn(?f)` answer nothing at 41763b318: the kernel's test
  reads no type off an operation's reference (`inc` is typed as a sort named `inc`) nor off a
  closure (a handle). `fn(mkF())` answers 1 under A only because the call is trusted and runs no
  test. The values carry what the test needs: an `OpRef` names its operation, whose signature is
  the type; a `Closure` holds its parameter pattern and body, on which the typer stamped theirs.
- An opaque sort, `sort Handle = ?`, is loaded with no body (`load_abstract_sort`) and never
  reaches the queue, so it has no domain under A either. The kernel's test reads no type off a
  host's handle (a stream, a map, a cell, a closure): it waits on one for ever.
- A column written at a sort with a domain that leaves a parameter open is a column at a type
  with a variable: 8DXVK's `rule viaM(?x: Marker) :- src(?x)` loads, and its query `viaM(?x)` is
  refused, "the type of `viaM`'s column `_1` is left open at this goal: it is `Marker[T = ?T]`",
  as `?x: List` is. It answered `[1]` by `Int64`'s provision.
- A spec gets no domain: a value typed at one is refused at load (074 stage 3), and with a domain
  at `Summable` the refusal of `SortDomain[T = Summable[T = Int64]].check` names another reason
  (wi582's row fails). So the plan's "a spec … gets a provision" has nothing to give one to.

**The workspace under A** (`s3b6-runs.sh … A`): 13 515 passed, 5 failed, 26 ignored. The five:
- 8DXVK's `query_domain_answers_an_operation_free_sort_by_provision`: `viaM(?x)` at `Marker`
  with its `T` open is refused, above.
- S3.5d's `a_sort_with_an_operation_or_a_parameter_has_none`: `KV[K = Int64]` has a domain now,
  as the plan asks.
- H6323's `a_generic_reader_decides_in_a_rule_body` and S3b.3's
  `a_type_with_no_domain_is_not_trusted`: `Map` is no interface type to `is_abstract_carrier_sort`
  (the host represents it and no sort provides it), so A gives it the outer-type test. The call
  `genHas(m(), "a")` is then trusted: `genMap` answers definitely and `notGenMap` is refuted,
  where both were conditional on `domain(?x, Map[…])`. The plan checks `Map` deep, as an
  interface type.
- DAPCN S2's `a_lambda_in_a_collection_is_typed_by_its_body`: `firstOf([lambda () -> 5], ?r)`
  answers nothing where it answered 1. `firstOf`'s column `?fs` is inferred at `List[T = () ->
  ?X]`, which has a domain once an arrow has one, and its element's `check` is the test that
  reads no closure's type.

The census under A: the written columns at a function type (7), at `Marker` (1) and at `Map` (2)
have a domain, and so do the inferred ones at a function type (15) and at `Map` and `Cell` (12),
which stay unchecked (step 5 checks a sort with constructors only). Left with none: the interface
types (`Stream` 13, `Set` 4, `Sp`, `Cap`, `Bag`, `Leaf`), the specs, the constructors written as
a type, the projections, the declined sorts, and `requires SortDomain[T = X]` at `Ticker` (a
spec) and at a tuple holding an arrow (the requirement's search reads an arrow as a former with
no instance). `Mon` and `KV[K = Int64]` have one; `Base`'s refusal is the later load's, by design.

## S3b.6a — measured (2026-12-11)

Step 6a: the type test reads a function value's type and the sort of a value the host makes. The
census and the prototype are in `s3b6-probe.patch` (`value_type.rs`, `s3b6a_census`,
`s3b6a_value_type`), the prototype behind `ANTHILL_S3B6_READ=1`.

**What the test reads today** (41763b318, the debug CLI, `s3b6-p10-fnvals.anthill`; every probe
program of S3b.6 and S3b.6a is `docs/measurements/077-s3b/s3b6-p*.anthill`):

```anthill
operation inc(x: Int64) -> Int64 = x + 1
operation boom(x: Int64) -> Int64 effects {Error} = x
operation mkF() -> (Int64) -> Int64 = inc
operation mkL() -> (Int64) -> Int64 = lambda (x: Int64) -> x + 2
rule fn(?f: (Int64) -> Int64) :- true
rule fnE(?f: (Int64) -> Int64 @ {Error}) :- true
```

| goal | the value the test meets | the type it reads | answers |
|---|---|---|---|
| `fn(inc)`, `?f <=> inc, fn(?f)` | the reference, a node with no stamped type | `inc`, a sort named so | nothing |
| `?f <=> mkF(), fn(?f)` | the evaluator's `OpRef`, as a term | `OpRef` | nothing |
| `?f <=> mkL(), fn(?f)` | a closure, spliced in a node | none: a handle | 1, conditional on `domain(<Closure>, (Int64) -> Int64)` |
| `fn(lambda (x: Int64) -> x + 3)` | the lambda's node | its stamped `(Int64) -> Int64` | 1 |
| `fnE(boom)`, `fnE(inc)` | the reference | `boom`, `inc` | nothing |

**The prototype** reads an operation's reference (written, or the evaluator's `OpRef`) as the
arrow the typer gives the reference (`operation_as_function_value`, a `∀` instantiated); a nullary
operation's term as the call it is, at its result type; a closure as the arrow of its parameter's
type (stamped, else written on the pattern) and its body's stamped type, with no effect; and a
host's handle (a map, a stream, a cell, a KB, a substitution, a fact reference) as the sort it
represents at fresh parameters. With it every goal of the table answers 1 definitely, and over

```anthill
fact fns(inc)
fact fns(shout)       -- operation shout(x: String) -> String
fact fns(boom)
rule pickF(?f) :- fns(?f), fn(?f)
```

`pickF(?f)` answers `inc` alone, where today it answers nothing: `shout` is refused at its type,
`boom` at its effect.

A closure's effect row is on no part of the value: the prototype reads one as pure, which is
right for every closure the typer admits at a pure column and too weak for one a host hands in.
The lambda's own stamped type, read where the closure is made, would carry it.

**What 6a does not reach.** Over `rule inSet(?s: Set[T = Int64]) :- true`, `inSet(s12())` with
`s12()` a `HashSet[T = Int64]` answers nothing with the prototype too. The value the column meets
is the `HashSet` whose field `m` is the host's map; read with that map's sort at fresh parameters,
the set's element type is still unknown, and the comparison with `Set[T = Int64]` refuses it. The
element type is in the map's keys: reading it is the deep check of 6c.

**The workspace** (`s3b6-runs.sh … off off+ANTHILL_S3B6_READ=1`): with the probe alone, 13 520
passed, 0 failed, 26 ignored; with the read, 13 517 passed, 3 failed. The census of the type test
over the run: no test hands a function value to a column at a function type (the two verdicts at
an arrow are pw9a0's lists, refused by design); 4 are a nullary operation's call at a list, which
the read leaves as it is; 9 are a host's map at `Map[K = String, V = Int64]`, all in H6323 and
S3b.3, and waiting today. The three that fail are those maps: `genMap`, `viaVar`, `getVar` and
`genMapSize(2)` answer definitely, `notGenMap` and `notViaVar` are refuted, and S3b.3's `viaMap`, which calls
`anyP(noMap())`, answers definitely, where each asserts the conditional answer of a test that waits.

**The host's value read by its sort alone is the shallow test.** The map reads as `Map` with its
parameters unknown, which the comparison takes as any type, so the test holds without reading a
key. Over

```anthill
operation m() -> Map[K = String, V = Int64] = Map.put(Map.put(Map.empty(), "a", 1), "b", 2)
operation mInt() -> Map[K = Int64, V = Int64] = Map.put(Map.empty(), 1, 1)
rule isSI(?x: Map[K = String, V = Int64]) :- true
rule anyMap(?x) :- ?x <=> m()
rule anyMap(?x) :- ?x <=> mInt()
rule viaAny(?n) :- anyMap(?x), isSI(?x), ?n <=> 1
```

`viaAny(?n)` answers 1 twice, each conditional on `domain(<Map>, Map[K = String, V = Int64])`,
today; with the read, 1 twice definitely: the map of `Int64` keys passes a column of `String`
keys. Read with its parameters as variables that wait instead, the map's test waits as it does
today, and the read decides nothing the suite asks. A map's parameters are in its entries, which
6c's deep check reads.

**Decided with the user (2026-12-11), "Move them to 6c".** 6a reads function values alone: an
operation's reference and a closure. A value the host makes keeps waiting at the type test, as it
does today, and 6c reads it with what it holds. The host arms of the prototype are dropped from
the build; the three tests above stay as they are.

**A closure's type is its lambda's stamp** (probe `s3b6-p13-closures.anthill`, `ANTHILL_S3B6_DEBUG` printing the type the
typer stamped on each lambda the evaluator makes a closure of):

```anthill
operation boom(x: Int64) -> Int64 effects {Error} = x
operation mkL() -> (Int64) -> Int64 = lambda (x: Int64) -> x + 2
operation mkLE() -> (Int64) -> Int64 @ {Error} = lambda (x: Int64) -> boom(x)
operation constF[A](a: A) -> (Int64) -> A = lambda (u: Int64) -> a
operation mkI() -> (Int64) -> Int64 = constF(5)
operation mkS() -> (Int64) -> String = constF("s")
rule fn(?f: (Int64) -> Int64) :- true
rule fnE(?f: (Int64) -> Int64 @ {Error}) :- true
rule anyF("L", ?f) :- ?f <=> mkL()
rule anyF("LE", ?f) :- ?f <=> mkLE()
rule anyF("I", ?f) :- ?f <=> mkI()
rule anyF("S", ?f) :- ?f <=> mkS()
rule pickP(?t) :- anyF(?t, ?f), fn(?f)
rule pickE(?t) :- anyF(?t, ?f), fnE(?f)
```

| goal | today | the prototype | right |
|---|---|---|---|
| `pickP(?t)` | L, LE, I, S, each waiting | L, LE | L, I |
| `pickE(?t)` | L, LE, I, S, each waiting | L, LE | L, LE, I |

The stamps: `mkL`'s lambda `(Int64) -> Int64`, `mkLE`'s `(Int64) -> Int64 @ Error`, `constF`'s
`(Int64) -> !A`, at both calls. So the stamp carries the effects the prototype's rebuild from the
parameter and the body dropped (LE passes the pure column), and a lambda written in a generic
operation is stamped at the operation's parameter, whose binding at the call (`A = Int64` for
`mkI`, `String` for `mkS`) is on no part of the closure: since WI-20260919-N31XX a frame keeps no
type arguments, and a body's read of one is a dispatch through a requirement. Read at `!A`, `I`
is refused where it belongs; read with `A` unknown, `S` would pass where it does not. Neither is
sound: such a closure waits, as it does today.

## S3b.6a — the build (2026-12-11)

**One rule for both kinds of function value.** A function value is read at the type the typer
gives it when that type names no variable and no type parameter; otherwise a type test waits on
it, as it waited on every closure before. Nothing is refused or passed on a guess.

- An operation's reference — the evaluator's `OpRef`, the term an `OpRef` is, or the bare name of
  an operation with parameters and a body the evaluator runs — is at the arrow the typer gives the
  reference (`eta::operation_as_function_value`), effects included. A generic operation's is a ∀,
  and the type test compares types and instantiates none: read at fresh variables, `idf[T]`'s
  `(?T) -> ?T` was refused at `(Int64) -> Int64` (measured), so it waits. Unifying the ∀ with the
  bound instead would refuse `idf` at `(Int64) -> Int64 @ {Error}`, where a pure function passes.
  With every generic reference waiting, the evidence a reference carries (`dict`, `opreqs`) needs
  no rule of its own: a reference with no type parameter is fixed at the instance its arrow
  already is.
- A closure is at its lambda's stamp, which the evaluator now keeps on the closure where it makes
  one (`Closure::lambda_type`, set in `reduce_lambda` and `closure_of_applied_lambda_node`, copied
  by the conversion's copy). A closure converted where it is used (proposal 073 §2) waits: its
  results are `Base` instances where its stamp says `Carrier`.
- The bare name of an operation with no parameters is its call at a value (WI-6Q43W) and is read
  as before; so is the name of an operation with no body the evaluator runs as a value
  (`BigInt.gt`), which the typer makes no reference of.

Where: `kb/typing/value_type.rs` (`closure_value_type`, `reference_value_type`,
`operation_reference_type`, called from `value_type_term_d`), `kb/term_view.rs`
(`opref_operation`), `eval/closure.rs` (`lambda_type`), `eval/eval.rs`, `eval/instance.rs`. The
prototype's host arms are gone (6c's).

**Found on the way, not 6a's.** `Sp.mk(car(n: 1))` called in a rule body hands back `Car.mk`'s
closure unconverted, where an operation body's call converts it (`getB`), and `tagOf` cannot apply
it: its call stays conditional, today and with 6a. The type test now passes that closure at
`(xs: List) -> Base` definitely, as the comparison takes `Carrier` where `Base` is wanted — as it
takes a plain `Carrier` value at a `Base` column today (probe `s3b6-p14-conv.anthill`). Both are the reading of an
interface type, 6c's.

## S3b.6a — back-outs (2026-12-11)

Temporary switches, `ANTHILL_S3B6A_BACKOUT` holding their letters, one build, the five rows of
`wi_v69ps_s3b6a_function_values_test` run under each:

| back-out | what it does | fails |
|---|---|---|
| [R] | no reference read, as before | `an_operations_reference_is_at_its_signature`, `a_closure_is_at_its_lambdas_type` (by `mkF` and `same`), `a_type_that_names_a_variable_waits` |
| [C] | no closure read, as before | `a_closure_is_at_its_lambdas_type`, `a_type_that_names_a_variable_waits`, `a_closure_converted_where_it_is_used_waits` |
| [F] | a type read whatever it names: a stamp as it is, a ∀ at fresh variables | `an_operations_reference_is_at_its_signature`, `a_closure_is_at_its_lambdas_type` (by `same`), `a_type_that_names_a_variable_waits` |
| [V] | a converted closure read at its stamp | `a_closure_converted_where_it_is_used_waits` |
| [B] | the name of an operation with no body read as a reference | `an_operations_reference_is_at_its_signature`, `a_type_that_names_a_variable_waits` |

`no_function_value_is_an_int` passes under each, by design.

## S3b.6a — the spec text (proposed, 2026-12-11)

In `docs/kernel-language.md` §5.3, after "A tuple's `check` is its components' `check`.":

> **The conformance check reads a function value's type** (proposal 077 §9).
> An operation's reference is at its signature, effects included.
> Over `operation inc(x: Int64) -> Int64` and `operation boom(x: Int64) -> Int64 effects {Error}`, `rule pure(?f: (Int64) -> Int64) :- true` holds of `inc` and not of `boom`.
> `rule raising(?f: (Int64) -> Int64 @ {Error}) :- true` holds of both.
> A closure is at the type of its lambda, effects included.
> The check waits where that type has a variable or a type parameter.
> A closure made by `operation constF[A](a: A) -> (Int64) -> A = lambda (u: Int64) -> a` waits: what `A` was is on no part of it.
> A generic operation's reference waits too: `idf[T]`'s type is a `∀`, which the check does not instantiate.
> A closure whose result is converted where it is used (§8.2) waits.
> A value the host makes, a map or a stream, waits.

**Decided with the user (2026-12-11): the spec text, "Apply as shown"** — in
`docs/kernel-language.md` §5.3, after "A tuple's `check` is its components' `check`.".

## S3b.6a — the gate (2026-12-11)

On the build, the back-out switches removed:

- `scripts/test.sh`, full: 13 525 passed, 0 failed, 26 ignored — 13 520 before, and the five rows
  of `wi_v69ps_s3b6a_function_values_test`.
- `scripts/families.sh`: passes, no verdict moved.
- `ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p anthill-core`: 12 430
  passed, 0 failed, 9 ignored, the recipe observed `TWO-STEP`.

The review (`/code-review high`) asked whether a fact holding an operation's name, now keyed by
the name's arrow where the program loads, is met by its goals and keeps its key across a later
load: no test moved, under the shared base or two steps. A generic operation's name now waits at
a column that is no function type, where it was refused: kept, as the spec text says. The
per-record cost of the reader (`qualified_name_of` and a compare on every record whose arguments
are all named) was left: the full run's tests took 306.7 s summed, against 308.6 s for the run
before the read (`runs6a/off`, the census probe's build with the read off).

## S3b.6b — measured (2026-12-11)

Step 6b: a sort with no constructors gets a domain whose dictionary carries its type's arguments,
so `check` tests the whole type (`Marker[T = Int64]`, a function type). Measured on 3ffbf72dc.
Probe programs: `docs/measurements/077-s3b/s3b6b-p17-6b.anthill` (with `-p17 -p18` for the
written `check`, `-p17 -p19` for an operation's requirement, `-p17 -p20` for a parameter's).

```anthill
sort Marker
  sort T = ?
end
sort Tag   entity tag(n: Int64)    requires Marker[T = Int64]   end
sort STag  entity stag(s: String)  requires Marker[T = String]  end
fact markers("tag", tag(n: 1))
fact markers("stag", stag(s: "a"))
sort Holder   entity holder(m: Marker[T = Int64])     end
sort Handler  entity handler(f: (Int64) -> Int64)     end
fact named("inc", inc)  fact named("shout", shout)  fact named("boom", boom)   -- boom raises Error

rule passM(?t)  :- markers(?t, ?m), anyMarked(?m)            -- anyMarked(?m: Marker[T = Int64])
rule passML(?t) :- markers(?t, ?m), marks([?m])              -- marks(?l: List[T = Marker[T = Int64]])
rule passMH(?t) :- markers(?t, ?m), held(holder(m: ?m))      -- held(?h: Holder)
rule passFL(?t) :- named(?t, ?f), fnL([?f])                  -- fnL(?l: List[T = (Int64) -> Int64])
rule passFH(?t) :- named(?t, ?f), handled(handler(f: ?f))    -- handled(?h: Handler)
rule checkM(?t) :- markers(?t, ?m), SortDomain[T = Marker[T = Int64]].check(?m)
rule checkF(?t) :- named(?t, ?f), SortDomain[T = (Int64) -> Int64].check(?f)
operation atMarker() -> Int64 = countAt[X = Marker[T = Int64]]()   -- countAt requires SortDomain[T = X]
```

| goal | today | prototype B |
|---|---|---|
| `passM`, `passML` | `tag` | `tag` |
| `passFL` | `inc` | `inc` |
| `passMH` | `tag`, `stag` | `tag` |
| `passFH` | `inc`, `shout`, `boom` | `inc` |
| `checkM` / `checkF` | refused at load, "no provider answers" | `tag` / `inc` |
| `atMarker`, `atArrow` (`countAt[X = (Int64) -> Int64]()`) | refused at load | refused at load (not covered) |
| `held(?h)` | `?_`, conditional on `domain(?_, Holder)` | `holder(m: ?_)`, conditional on the field's test |

Every answer is definite unless said. Today a column at `Marker[T = Int64]` or at a list of one
is right already: its one goal is the conformance guard, which tests the whole type (and, since
6a, reads a function value's type). **What is wrong today is a sort whose FIELD is at such a
type.** `Holder` and `Handler` have no domain ("field `m` … has a type with no `SortDomain`"), so a
column at one tests its outer sort alone, and `holder(m: stag(s: "a"))` is a `Holder`.
`Box[T = Int64]` over `entity box(m: Marker[T = T])` refuses `box(m: stag(s: "a"))` today
(`s3b6b-p20-6b-limits.anthill`): the guard reads `Box`'s `T` off the field's value, so a
parameter's case leaves no gap.

**What the run time already does.** A type whose sort has no domain is evidence the resolver
reads: `domain_evidence_of_type` answers `NoDomainType`, and `apply_check` and `apply_domain`
answer the conformance question at the whole type, a bound value tested and an unbound one
waiting (`lower_apply_domain`). A rule-body citation passes the type itself where it builds no
dictionary (`concrete_domain_or_type`, S3.3), and an operation body's citation passes
`__passed_type(T)` (S3.5b). What keeps these types from a domain is the typer at load:
`bound_is_fillable`, `sort_domain_route`, the derivation's `field_fillable`, and the fetch of a
written `SortDomain[T = X]` bracket.

**Prototype B** (`s3b6b-probe.patch`, `ANTHILL_S3B6B=1`): a function type, and a marker applied —
a sort with no constructors and a type parameter that takes the outer-type test
(`why_no_outer_type_test`), each parameter written — with no variable and no projection, are their
own domain: the typer counts them fillable, a route at one is the type itself, a field at one is
filled through the type, and a written `SortDomain[T = X]` at one dispatches through the type. So
the dictionary is the type, which carries every argument; prototype A's `Dictionary(impl:
Marker)` carried none. An operation body's route keeps S3.5b's whole-type pass, since eval builds a
dictionary from a route and a type is none. An operation's own `requires SortDomain[T = X]` at a
call is not covered: it is supplied by the provider search, which finds no provision at such a
type, and eval's requirement slot holds a dictionary.

**The workspace under B** (`s3b6b-runs.sh … B off`): 13 525 passed, 0 failed, 26 ignored, and the
same with the switch off, as at 3ffbf72dc. No test moves: no row relies on these types having no
domain. The two rows that assert an operation's requirement at such a type is refused (S3.5d's
`countAt[X = KV[K = Int64]]()`, HWD8A's tuple holding an arrow) stay refused, B not covering it.

**The census under B** (`s3b6b-census.py`; one line per site where such a type gives a domain, a
site counted once):
- a written typed column at a function type: 12 sites in 8 tests, now with its `check` and `fill`
  where it had the guard alone (`(Int64) -> Int64`, `Function[E = {Error}, A = Int64, B = Int64]`,
  `(Summable) -> Int64`, `(a: Int64, b: Int64) -> Bool`, …); no written column at a marker applied
  whole (8DXVK's `?x: Marker` leaves its parameter open, and keeps the guard);
- a field at such a type: 164 sites in 75 tests' sorts, 161 at a function type and 3 at a marker
  (`Pair[A = String, Z = Int64]`, `Wide[W = Int64]`, `Wide[W = String]`);
- a dictionary built at load with such a type as a part: 11 sites in 8 tests;
- a written `SortDomain[T = X]` goal at one: none outside the probes;
- none in the stdlib.

**Which sorts gain a domain** (a second run under B, the census widened by the kinds `derived`,
`column-at-new` and `query`; 13 525 passed, 0 failed): 163 sorts in 75 tests gain a derived
domain, each one a field site above names, none in the stdlib. No column the suite writes and no
query's typed variable is at one of them, or at a type holding one. The probes' `held` and
`handled` are the only columns that are. So nothing in the suite reads the new domains, which is
why no test moves.

**An operation's requirement.** The interpreter carries an operation's requirements as
dictionaries: `try_eval_requirement_chain_node` returns a `Dictionary`, and the slots of a frame,
a closure and an effect handler hold one (six declarations). So the type B passes has no place
there. Two ways to give it one, put to the user as question 6b.1:
- (A) The provider names its type. `SortDomain` is its own provider at such a type, and its
  dictionary names the application it is for, under the key CXR5B gave a provider that provides a
  spec at more than one: `Dictionary(impl: SortDomain, at: SortDomain[T = Marker[T = Int64]])`.
  It is passed everywhere B passes the bare type. The interpreter is unchanged; the resolver
  reads the type off the dictionary. Not built yet.
- (B) The type itself, everywhere. The interpreter's slots hold a type as well as a dictionary,
  and a container's dictionary holds one as a part (`List[T = (Int64) -> Int64]`'s).

**DECIDED (user, 2026-12-11), question 6b.1: "I think we should remove other channel".** One
channel: the typer writes a requirement dictionary at load, and the run time uses it. A type is
not passed where a dictionary goes. So markers and function types get a real dictionary that
carries their arguments (A), and the path that passes a type itself (S3.3's citation at a type
with no domain, S3.5b's `__passed_type`, the resolver's reading of a type as evidence) is to be
removed. What uses that path today, and in which step each use goes, is measured next.

**Why a marker needs a dictionary that carries its arguments** (`s3b6b-p21-6b-generic.anthill`, with
p17): code written once for every type is handed a dictionary by its caller. Over `sort Wrap { sort
T = ?; entity w; rule el(?x: T) :- true }`, `passW(?t) :- markers(?t, ?m), Wrap[T = Marker[T =
Int64]].el(?m)` answers `"tag"` alone, today and under B. Today it does so through the other
channel: the caller hands `el` the type itself (S3.3). Without that channel `el` needs a
dictionary for `Marker[T = Int64]`, and the dictionary must carry `Int64`, or `el` cannot refuse
`stag(s: "a")`.

**The user's question: "Why we can't use required channels for this?"** It can. A provision's
conditions are the parts of its dictionary (`List`'s `SortDomain[T = T]` is why its dictionary holds
`Int64`'s). So a marker's domain is an ordinary provision with one condition per parameter,
`Marker provides SortDomain[T = Marker[T = T]] :- TypeValue[T = T]`, derived by the kernel. The
typer builds `Marker[T = Int64]`'s dictionary as any other: Marker's provider with `Int64`'s
`TypeValue` inside. The condition is `TypeValue` and not `SortDomain`: the check compares `Int64`,
as a type, with what the value's sort declares (`Tag requires Marker[T = Int64]`); a `tag` holds no
`T` value. `TypeValue` is derived for every sort and is its type (`type_value` rebuilds it), so the
check rebuilds `Marker[T = Int64]` from the dictionary and tests the value against it. This replaces
A's `at:` key. `Function` takes the same shape over `A`, `B`, `E`; an arrow has no `TypeValue` yet
(reflect.anthill), and an effect row's is not checked yet.

**One more user of the other channel**, found while listing them: a derived `fill` or `check`
passes a field's type where the field's domain has no condition (`Int64` for a field `n: Int64`,
`fill_derive::evidence`'s `Evidence::Type`), and the resolver builds the dictionary from the type
at run time (`domain_evidence_of_type`, WI-20260925-SHED7). Not counted yet.

**Why the requires channel finds nothing today** (asked by the user, 2026-12-11: "at first - we
shoud understand, why require channel don't work and describe a mechanism, how it should work").
The channel works; there is no provision for it to find.
- A marker: the loader derives `SortDomain` for a sort with no constructors only where it has no
  type parameter (`kb/load.rs`, the `param_refs.is_empty()` arm of the domain job): "A sort with
  a type parameter is not queued: its test is the deep one (077 question 9, refined 2026-12-05),
  not built." A provision with no condition gives one dictionary for every `T`, so its `check`
  cannot know `T`: prototype A's, which let `stag` through.
- A function type: nothing derives one, and kernel-language §8.4's former rule says a `provides`
  row is written on a sort and an arrow is none, against §4.4's "every arrow is a `Function`".
- So `countAt[X = Marker[T = Int64]]()` and the written bracket are refused at load, `Holder` is
  declined, and a rule's column falls back to the type itself.

**The mechanism** (proposal 077 question 9's "a provision each", 2026-11-27, with the deep test of
2026-12-05):
1. The kernel derives, for each marker, `Marker provides SortDomain[T = Marker[T = T]] :-
   TypeValue[T = T]`, one condition per parameter; and the same for `Function` over `A`, `B`, `E`,
   an arrow read as `Function[A, B, E]`.
2. The typer builds the dictionary by the ordinary search: Marker's provider with `Int64`'s
   `TypeValue` inside. Every place takes it: a column, a derived field, a call's `requires`, a
   written bracket.
3. At run time `check` rebuilds `Marker[T = Int64]` from it, as `type_value` does, and tests the
   value at that type. `fill` of an unbound value waits.
4. Missing today: an arrow's `TypeValue` ("An arrow has none yet"), an effect row's (not checked),
   the run-time reading in 3, and the refusal of a later load that gives a marker an operation.

**`TypeValue` at a function type, measured** (the user, 2026-12-11: "You want tio say that
TypeValue for function types not exist ?!!"; `s3b6b-p22-typevalue-arrow.anthill`,
`s3b6b-p23-typevalue-function.anthill`, the debug CLI on 3ffbf72dc with B's patch, switch off):
- `TypeValue.type_value[T = Function[A = Int64, B = Int64]]()` answers `Function[A = Int64, B =
  Int64, E = Nothing]`, and so does `tvGen[X = Function[A = Int64, B = Int64]]()` under `requires
  TypeValue[T = X]`. `Function` is a sort, and its `TypeValue` is derived as any sort's.
- The same type written as an arrow is refused at load: `type_value[T = (Int64) -> Int64]()`, "its
  carrier is `Int64 -> Int64`, a tuple or an arrow, and no provision of `anthill.reflect.TypeValue`
  …", and `tvGen[X = (Int64) -> Int64]()`, "a STRUCTURAL FORMER … nothing provides
  `anthill.reflect.TypeValue` at it".
- `Function[A = Int64, B = Int64, E = {Error}]` is refused: "unresolved:
  `anthill.reflect.TypeValue[T = {Error}]` (no impl provides …)".
So reflect.anthill's "An arrow has none yet" is about the arrow's spelling: the provider search
does not read an arrow as the `Function` it is (§4.4), and a non-empty effect row has no
`TypeValue`. Both are gaps of the requires channel, which the mechanism for `Function` needs closed.

**The row comes back as `Nothing`** (the user, 2026-12-11: "E shoukd be empty row, not Nothing";
"A -> B is just a syntax for Functoon[A,B]"; `s3b6b-p24-typevalue-row.anthill`):
`type_value[T = Function[A = Int64, B = Int64, E = {}]]()` answers `Function[A = Int64, B = Int64,
E = Nothing]`, as the same call with `E` left out does, and `tvFunEmpty() = Function[A = Int64, B =
Int64, E = {}]` is `false`. `Nothing` is the bottom sort (`nothing.anthill`), not the empty row
(`EffectExpression.empty_row`): `TypeValue` at a function type answers another type than it was
asked at. Where the row becomes `Nothing` is not found yet. So the requires channel has three
faults at a function type, all older than 6b: the arrow spelling is not read as the `Function` it
is; `E = {}` comes back as `Nothing`; a non-empty row (`{Error}`) has no `TypeValue`.

## S3b.6b — the requires channel at a function type (2026-12-11)

**DECIDED (user, 2026-12-11): "Yes, fix them in 6b".** The three faults above are fixed in 6b,
before `Function`'s domain, which needs them.

**Where each fault was** (the debug CLI, the probes `s3b6b-p22` to `s3b6b-p28`):
- `{}` came back as `Nothing`. The written type keeps `E = {}`
  (`s3b6b-p25-row-elab.anthill`: `tyEmpty()` is `Function[A = Int64, B = Int64, E = {}]`). The
  dictionary `type_value` is handed holds `Dictionary(impl: Nothing)` for `E`: no provision stands
  for an effect row, and the provider search answered `TypeValue[T = {}]` with `Nothing`'s, the
  matcher counting the bottom type compatible with the empty row (`dispatch_values_match` →
  `types_compatible`). `type_pattern::two_rows` already named it ("THE EMPTY ROW HAS TWO
  SPELLINGS … `Nothing`, where a `TypeValue` reports it") and worked around it there.
- `{Error[T = String]}` had no `TypeValue`, for the same reason: no provision for a row.
- An arrow did not reach `Function`'s provision. `Function`'s derived `TypeValue` row is written
  at the bare `Function` (as every derived row of `PartialEq`, `Eq` and `TypeValue` is), which the
  matcher's arm (3) compares by sort, and an arrow names no sort there.

**The fixes** (behind the temporary back-out `ANTHILL_S3B6B_BACKOUT`, letters `a` and `r`):
- (a) `candidates::match_candidate_against_goal`, arm (1.4): at a provision written at `Function`,
  bare or applied, the goal's arrow is matched as the `Function` application it is, through
  `type_pattern::arrow_as_function` (made `pub(super)`).
- (r) `synth::row_type_value_instance`, beside `tuple_instance`: a closed row provides `TypeValue`
  where each of its labels does; its dictionary holds one sub-dictionary per label in the row's
  canonical order, under `TypeExtractor.EffectsRows`, and
  `provider_constraint::type_of_type_value_dictionary` reads it back as that row
  (`build_canonical_effects_rows`). A row with an open tail or a lacks label is refused, naming why.

**After them** (the debug CLI):

| call | before | after |
|---|---|---|
| `type_value[T = (Int64) -> Int64]()` | refused at load, "a tuple or an arrow" | `Function[A = Int64, B = Int64, E = {}]` |
| `tvGen[X = (Int64) -> Int64]()`, `requires TypeValue[T = X]` | refused at load | the same |
| `type_value[T = Function[A = Int64, B = Int64, E = {}]]()` | `… E = Nothing]` | `… E = {}]` |
| that answer `=` the written type | `false` | `true` |
| `type_value[T = Function[A = Int64, B = Int64, E = {Error[T = String]}]]()` | refused, no `TypeValue[T = {Error[T = String]}]` | that type, and `=` it is `true` |
| `type_value[T = (Int64) -> Int64 @ {Error[T = String]}]()` | refused | `Function[A = Int64, B = Int64, E = {Error[T = String]}]` |
| `type_value[T = Function[…, E = {Error}]]()` | refused | refused, unchanged: `type_value[T = Error]()` is refused alone, `Error`'s `T` open |

### S3b.6b — the refusals at an arrow (2026-12-11)

**The workspace with (a) and (r) on** (`s3b6b-runs.sh … off`, before the refusals were
reworked): 13 511 passed, 14 failed, 26 ignored. Each of the 14 pinned the old rule "an arrow has
no `TypeValue`": a refusal at a plain arrow that now loads, or the old refusal's text.

**The refusal is reworked to match** (`kb/typing/dict.rs`). An arrow is read through as a tuple
is, for the library's specs (`TypeValue`, `TypePattern`): the refusal names the PART that has no
instance, and not the arrow.
- `former_carrier` answers `FormerCarrier::In { carrier, kind, part }` where the carrier is a
  tuple or an arrow the spec reads through and some part has no instance (`former_part`), and
  `At` where it does not read through it.
- `former_part` names a part that has no instance whether or not it is a former. Only a former
  was named before, so a tuple holding a sort with no `TypeValue` was no refusal's:
  `tyOf((1, t))` over `t: Term` LOADED AND DIED WHEN RUN ("`__req_typevalue` not bound in caller
  frame"; MEASURED on the tree before (a) and (r), so it predates 6b). It is now refused at load.
- `FormerCarrier::Within` (a sort holding a former among its type arguments) is gone: a sort
  holding an arrow is refused as at any type argument with no instance, by the library's no-row
  text. So is `FormerCarrier::InTuple`, which `In` subsumes.
- `caller_writeable_application` reads an arrow's parts for the library's specs, as it reads a
  tuple's: `tyOf(f)` over `f: (E) -> Int64` is told to declare `requires TypeValue[T = E]`, where
  it loaded and died when run once (a) gave an arrow an instance (MEASURED).

What each refusal says now (the debug CLI; `Term` has no `TypeValue`):

| call | refusal |
|---|---|
| `tyOf(lambda (x: Term) -> 1)` | "its carrier `Term -> Int64` is an arrow, which provides `TypeValue` where each of its parts does, as the `Function` application it is, and nothing provides it at its part `Term`" |
| `tyOf((1, lambda (x: Term) -> 1))` | "… is a tuple, … nothing provides it at its component `Term`" |
| `tyOf((1, t))`, `t: Term` | the same, at its component `Term` (loaded and died before) |
| `tyOf(some(lambda (x: Term) -> 1))` | "no row of `TypeValue` answers here, and none may be written …" |
| `type_value[T = (Int64, (Term) -> Int64)]()` | the dispatch's: "unresolved: `TypeValue[T = Term]`" |
| `g[E](f: (E) -> Int64) = tyOf(f)` | "holds `E`, a type parameter of the CALLING operation … Declare `requires TypeValue[T = E]`" |
| `same((1, f), (1, f))`, `f: (Int64) -> Int64`, `PartialEq` | unchanged: nothing provides `PartialEq` at the component `Int64 -> Int64` |

**The 14 tests**, each kept on its refusal by an arrow over `Term`, its text updated, and a row
added that RUNS the plain arrow it was refused at:
`wi_411a7::a_tuple_holding_an_arrow_answers_its_type` and
`an_arrow_over_a_callers_parameter_needs_its_evidence`;
`wi_5cdn5::a_raised_arrow_is_caught_at_its_type` (`caughtFn(5)` catches the closure and applies
it, `15`; nested boundaries at `(String) -> Int64` and `(Int64) -> Int64` answer `"outer"`);
`wi_9wvt7_reify_rule_body::a_rule_body_boundary_at_an_arrow_catches_it`;
`wi_hwd8a::a_pattern_at_a_tuple_holding_an_arrow_admits_its_type`;
`wi_n31xx::a_plain_arrow_is_handed_its_dictionary`, `a_boundary_at_an_arrow_lets_another_label_pass`
(the hazard of the body-less callee row: the `Other` passes a boundary at `(Int64) -> Int64`) and
`a_construction_at_a_plain_arrow_runs`. Renamed: `wi_5cdn5::a_raise_at_a_former_is_refused_at_the_raise`
→ `a_raise_at_a_former_with_no_instance_is_refused_at_the_raise`;
`wi_9wvt7_review5::a_former_beside_the_callers_parameter_is_the_formers_refusal` →
`a_part_with_no_instance_beside_the_callers_parameter_is_its_refusal`;
`wi_9wvt7_type_value_bracket::an_arrow_has_no_instance` → `an_arrow_over_a_type_with_no_instance_has_none`;
`wi_hwd8a::a_tuple_holding_an_arrow_is_still_refused` → `a_tuple_holding_an_arrow_with_no_instance_is_refused`.

The answers are compared BY VALUE with the type written out (`Function[A = Int64, B = Int64, E =
{}]`), not printed: the term holds a type application's arguments in the term store's canonical
order for a schema-less functor, interning order, which puts `Function`'s `E` first; the CLI prints
declared order. The written type compares equal, and so does `Function[A = Int64, B = Int64]`,
whose `E` defaults to `{}`.

### S3b.6b — back-outs of the requires-channel fixes (MEASURED 2026-12-11)

Four temporary letters of `ANTHILL_S3B6B_BACKOUT`, each alone, over the 599 tests of the files
the change touches (`scripts/test.sh -p anthill-core --test wi_tests -- …`):

| back-out | what goes | fails |
|---|---|---|
| none | — | 0 |
| `a` | an arrow matched as the `Function` it is | 13: every row that runs a plain arrow, and the refusals over `Term` whose text names `Term` (the arrow is named instead); and `an_arrow_over_a_callers_parameter_needs_its_evidence`, whose program with the clause declared LOADS AND DIES when run — the refusal reads an arrow's parts, which only (a) gives an instance, so the two hold together |
| `r` | an effect row's own `TypeValue` | 5: the rows that compare an answer with `E = {}` (`Nothing` comes back) |
| `p` | `former_part` naming a part that is no former | 6: every refusal over `Term`, each program loading and dying when run (MEASURED for `tyOf((1, t))` and `tyOf(lambda (x: Term) -> 1)`) |
| `c` | the arrow arm of `caller_writeable_application` | 1: `an_arrow_over_a_callers_parameter_needs_its_evidence`, its three programs loading (the first, run, dies) |

Each test names at its site the back-outs that fail it. Passing under all four by design:
`wi_9wvt7_review5::a_programs_spec_with_a_contract_that_holds_nowhere_is_told_so`,
`wi_n31xx::a_library_spec_at_a_former_inside_a_sort_is_refused_naming_a_value`,
`a_provision_contract_at_no_type_value_names_no_row`,
`a_users_spec_whose_library_contract_holds_nowhere_is_given_its_repair` — the type with no
instance is `Term`, however the arrow is read.

**Spec text owed** (at the spec-text stage, with the user): kernel-language.md §8.4 states "an
arrow has no instance" (~4526: `type_value[T = (Int64) -> Int64]()` refused) and the STRUCTURAL
FORMER rule (~4530: a sort with an arrow among its type arguments, `Error.reify` and `Error.raise`
at an arrow refused); `type_value_derive.rs`'s module doc says "An arrow has none."

**The workspace with the fixes on** (`s3b6b-runs.sh rustland/target/s3b6/runs6b4 off`,
2026-12-11): 13 533 passed, 0 failed, 26 ignored. That is 13 525 at 3ffbf72dc and the 8 rows
added here.

## S3b.6b — the whole-type test, built (2026-12-11)

The mechanism above, as built. Prototype B (`s3b6b-probe.patch`) is removed: no type is passed
where a dictionary goes for these sorts.

- **Which sorts.** A MARKER — a sort with no constructors and type parameters, whose chain
  declares no operation and no rule member — and `Function`. The loader queues every sort with no
  constructors (`load::exit_sort_with_body`), and one rule decides for both kinds
  (`fill_derive::why_no_outer_type_test`). `Function` declares `apply` and takes the test all the
  same: its values are function values, whose type step 6a reads.
- **A spec with rule members is no marker.** Found at the first run: `SortDomain` itself, whose
  `fill` and `check` are rule members, counts as declaring no operation (`sort_class` counts
  operations), took the test, and the layout check refused every load. Its members run through
  its provider's dictionary, so a value typed at it is its provider, as at a spec with operations.
- **The parameters.** Every type parameter, in declaration order, a marked structured one too:
  `Function`'s `E` (`effects E = ? default {}`) is tested as `A` and `B` are. They are not recorded
  in the table that fills a written type's unwritten parameters with fresh variables
  (`expand_unwritten_type_params`), so `Function[A = Int64, B = Int64]` keeps its default row, `{}`.
- **The provision.** `Marker provides SortDomain[T = Marker[T = T]] :- TypeValue[T = T]`, and the
  `Fillable` row beside it (`sort_domain_derive`).
- **The dictionary at load.** `typing::type_test_type` reads an arrow as its `Function`.
  `sort_domain_route` builds the dictionary from the route of `TypeValue` at each argument, for a
  column and a citation; a written bracket and a call's `requires` get it by the provider search.
  `bound_is_fillable` asks the builder, so a column at `Marker[T = Term]` (`Term` has no
  `TypeValue`) has no dictionary and keeps the guard. A whole-type test over a variable builds none
  (`domain_dictionary_over`): its column reads `SortDomain`s, not `TypeValue`s.
- **A field.** A field at a whole-type test that names no parameter of its sort is filled through
  its type, as every such field is (`fill_derive`'s `Evidence::Type`); the resolver tests the value
  at that type. A field that names a parameter of its sort (`Box`'s `box(m: Marker[T = T])`) gives
  the sort no domain, and the decline says why: the test reads `T` as a type, and `Box`'s
  dictionary holds its parameters' domains.
- **The run time.** `lower_apply_domain` rebuilds the type from the dictionary's `TypeValue`s, as
  `TypeValue.type_value` rebuilds one, and tests a bound value against it. An unbound value waits.
  `fill` and `check` alike. `fact_goals::dictionary_named_type` reads the same subs back as a type.
- **A later load** that gives a marker an operation is refused, as for the outer-type test.

**The probes after the build** (debug CLI):

| goal | before 6b | after |
|---|---|---|
| `passM`, `passML` | `tag` | `tag` |
| `passMH` (a field at `Marker[T = Int64]`) | `tag`, `stag` | `tag` |
| `passFL` | `inc` | `inc` |
| `passFH` (a field at `(Int64) -> Int64`) | `inc`, `shout`, `boom` | `inc` |
| `checkM` / `checkF` (the written test) | refused at load | `tag` / `inc` |
| `reqM` / `reqF` (`countAt[X = …]()`, `requires SortDomain[T = X]`) | refused at load | `1` / `1` |
| `passB` (`Box[T = Int64]` over `box(m: Marker[T = T])`) | `tag` | `tag`, the guard alone |
| `passW` (`Wrap[T = Marker[T = Int64]].el(?m)`) | `tag`, the type passed | `tag`, the dictionary passed |

**What still passes a type where a dictionary goes** (the other channel, for its own step): a
derived field's evidence (`Evidence::Type`, every field at a type with no parameter of its
sort's); a citation at a type with no dictionary (077 S3.3), now including a whole-type test over a
variable or over a type with no `TypeValue`; an operation body's `__passed_type` (077 S3.5b).

**Rows**: `wi_v69ps_s3b6b_whole_type_test_test`, eight.

**Which stdlib sorts take it** (`anthill query --max-results 0 … ProvidesConditionInfo(…)`, the
`SortDomain` rows conditioned on `TypeValue`): `Function`; the effect kinds `Effect`,
`EffectsRuntime`, `Modifiable`, `Modify` and `Permission` (as `Nothing` and `Suspension` took the
outer-type test in S3.5d); and `Instance`, the runtime's wrapper of a value at an abstract type
(proposal 073 §2), which no program or test types anything at. A value the host makes is 6c's and
6d's.

**Type constructors are left out** (MEASURED, `c100`–`c102`). `Concat`, `Without`, `FieldOf`,
`Project`, `Rename` and `Membership` took the test at first. A type written with one reduces to
another type, and the test reads no reduction: `SortDomain[T = Concat[A = (x: Int64), B = (y:
Int64)]].check(?r)` answered nothing over `(x: 1, y: 2)`, where it was refused at load before.
`why_no_outer_type_test` now declines them (`typing::is_type_ctor_sort`), and the written test is
refused at load again. FOUND, NOT 6b's: a COLUMN at that type (`rule colC(?r: Concat[A = (x:
Int64), B = (y: Int64)]) :- true`) refuses `(x: 1, y: 2)`, before 6b as after, where `(x: Int64, y:
Int64)` accepts it: the column's type is not reduced. Re-measured after the commit (2026-12-12,
both builds alike; probes `rustland/target/s3b6/probes/t/c102`, `d/d15`): a column at `Without[T =
(x: Int64, y: Int64), Drop = (y: Int64)]` refuses `(x: 1)` too; and where the typer knows the
argument's type (`recs` holding `(x: 1, y: 2)` alone) the program is refused at load, "expected
Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)". The typer reduces a type
constructor elsewhere (`typing::reduce_type_ctor`, at a call's result), not at a column's type.
DECIDED (user, 2026-12-12): step 6d takes it (the plan, above).

**The suite with the test** (`ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core --test
wi_tests`): 10 764 passed, 2 failed, both as planned. S3.5d's `KV[K = Int64]` has a domain now
(`a_sort_with_an_operation_or_a_parameter_has_none` → `a_sort_with_an_operation_has_none`, `KV`
moved out); hwd8a's `SortDomain` at `(Int64, (Int64) -> Int64)` is supplied now, so its refused case
is at `(Int64, (Term) -> Int64)`, refused naming `TypeValue[T = Term]`, and the supplied one is a
row of the new file (`atTupleArrow`).

## S3b.6b — the whole-type test, back-outs (2026-12-11)

One switch per part (`ANTHILL_S3B6B_BACKOUT`, upper-case letters; removed before the gate). First
run: all of `wi_tests`, optimized (`rustland/target/s3b6/bo6b.sh`), with the new file's rows
loading one shared program. With no switch: 10 767 passed.

| letter | the part backed out | `wi_tests` failed |
|---|---|---|
| Q | no marker or `Function` queued for a domain, as before | 9: hwd8a's refused case, 8 rows of the new file |
| V | the dictionary not read at run time | 8: 9wvt7's `a_rule_body_boundary_at_an_arrow_catches_it`, four of 6a's rows, three of the new file's |
| N | a type passed where the dictionary goes read as a sort's | 1: the field row |
| S | a column's and a citation's dictionary built on `SortDomain` | 2: `passLM` and `passLW`, each conditional |
| F | a field at a whole-type test not filled through its type | 2: `passFH` passes all four; `Box` given a domain |
| B | a column's fillability not asked of the dictionary's builder | 1: 8dxvk's column at the bare `Marker`, a panic: "a fillable ground bound `Marker` has a `SortDomain` dictionary at load" |
| M | a spec with rule members taken for a marker | 10 491: nothing loads |
| P | the test's parameters as a derived domain's | 0 |
| R | a marker's parameters recorded for the loader's expansion | 1: 8dxvk's bare `Marker` read `Marker[T = ?T]`, left open |
| U | `Function` declined for its `apply` | 9, as Q |
| T | the provision conditioned on `SortDomain` | 9, as Q |
| L | a later operation on a marker not refused | 1: the later-load row |
| K | a whole-type test's dictionary read with a sort's layout | 0 |
| X | a type constructor not declined | 1: the type-constructor row |

What the table showed, and what changed after it:

- **Q, U and T refused the shared program whole**, so every row that loaded it failed, a row
  meant to pass either way too. The rows now load a base and their own part (`program`), so a
  switch that refuses a part fails the rows that load it.
- **P failed nothing.** `Function`'s `E` is an `AbstractSort` (`effects E = ?` desugars to `sort E
  = ?` and a `requires`), so the two parameter lists differ only for a HIGHER-KINDED parameter
  (`sort HK[F[T]]`), which no row had. MEASURED (`c105`): `SortDomain[T = HK[F = Option]].check`
  answers `otag` alone, and under P `otag` and `ltag` (its sort requires `HK[F = List]`). A row
  drives it now. FOUND, NOT 6b's: a COLUMN at `HK[F = Option]` is refused at the query as
  `HK[F = Option[T = ?T]]`, left open, before 6b as after — R's mechanism, at `Option`.
  Re-measured after the commit (2026-12-12, probes `rustland/target/s3b6/probes/d/d16`, `d17`):
  on both builds `rule colO(?x: HK[F = Option]) :- true` and its goal `colO(?x)` are refused at
  load, "the type of `colO`'s column `_1` is left open at this goal: it is `HK[F = Option[T =
  ?T]]` … write the column's type in `colO`'s head", which the head does; the written
  `SortDomain[T = HK[F = Option]].check` answers `otag` with 6b. The site:
  `load::expand_unwritten_type_params_named` recurses into a written argument at a declared
  parameter and expands a bare `Option` there, the parameter being higher-kinded or not.
  DECIDED (user, 2026-12-12, "Add to step 6d"): step 6d takes it (the plan, above).
- **K failed nothing.** The run-time test read the dictionary on its own
  (`resolve`'s `type_test_dictionary_type`), and the reader K backed out
  (`fact_goals::dictionary_named_type`) served a parameter read's carrier and a fact key. The
  carrier is read by the guard, which runs beside the test, and facts are never filed at a marker
  (a value is filed at its own sort), nor found at a function type at all (`c108`:
  `FH[E = (Int64) -> Int64].fholder(h: ?w)` answers nothing over `fact fholder(h: inc)`, before 6b
  as after). The two readers are now one (`typing::whole_type_test_dictionary_type`), which the
  run-time test reads through.
  Re-measured after the commit (2026-12-12, probes `rustland/target/s3b6/probes/d/d18`, `d19`):
  with `fact fholder(h: inc)`, `fact fholder(h: dbl)` (`dbl(y: Int64)`) and `fact fholder(h:
  7)`, a goal at `FH[E = Int64]` answers `7`, and one at `FH[E = (Int64) -> Int64]`, at `FH[E =
  Function[A = Int64, B = Int64]]`, at `FH[E = (x: Int64) -> Int64]` or at `FH[E = (y: Int64) ->
  Int64]` answers nothing, on both builds; `heldAt[T = (Int64) -> Int64]`, through `SortDomain`'s
  dictionary, answers nothing with 6b (refused at load before it). THE CAUSE, read off the keys
  with a print added by hand and taken out: `inc`'s fact is filed under `__fact_type(Arrow(param:
  Int64, result: Int64, effects: EffectsRows(empty_row), binders: [x]))` — the reference's type
  (6a's `reference_value_type`) keeps the parameter's NAME — and the goal looks up the same arrow
  with no `binders` entry. The tree compares the two terms as they are, where kernel-language §4.4
  makes two arrows that differ only in their parameters' names one type
  (`typing::function_parts_at_one_binders`, which unification goes through). DECIDED (user,
  2026-12-12, "Add to step 6c"): step 6c takes it (the plan, above).
- **A marker a value's sort PROVIDES** (`Int64 provides Marker[T = Int64]`, 8dxvk's program) is
  tested as one it requires: `1` passes `Marker[T = Int64]`, column and written test, and fails
  `Marker[T = Bool]` (`c104`). A row drives it.

**Second run** (2026-12-11, debug, over `wi_v69ps`, `wi_hwd8a`, `wi_dapcn`, `wi_8dxvk` and
`wi_9wvt7`: 426 rows, all passing with no switch), with the rows split and the readers one. Each
row of `wi_v69ps_s3b6b_whole_type_test_test` and the switches that fail it ([M] fails every row:
nothing loads):

| row | fails under |
|---|---|
| a field at a marker or a function type | Q, U, F, N |
| the written test | Q, U, T, V, K |
| a call's requirement | Q, U, T |
| a column keeps its answers | V, S, K (passes Q, U, T by design) |
| a field over its sort's parameter (`Box`) | Q, F |
| a rule for every type (`Wrap`) | V, S, K, N (passes Q by design) |
| a later operation refused | L, Q |
| a spec with rule members | M |
| a type constructor | X, Q |
| a marker a value's sort provides | Q, V, T (passes S, K by design) |
| a higher-kinded parameter | P, Q, T, V, K |

Outside the file: hwd8a's refused case fails under Q, U and T; four of 6a's rows and 9wvt7's
boundary at an arrow under V and K; 8dxvk's bare-`Marker` column under B and R. Each says so at its
site. No other row of the selection moves.

## S3b.6b — the review (2026-12-11)

`/code-review high` over the step's diff, after the switches were removed. Five findings:

- **Fixed: a spec with rule members and no type parameter lost its outer-type test.** The step
  declined every sort with no constructors whose spec declares rule members, where only one with
  type parameters takes the new test. MEASURED before the fix (`c112`): over `sort Pickable rule
  pick(?x) end` and `PTag requires Pickable`, a field at `Pickable` passed a value of a sort that
  does not require it, and `SortDomain[T = Pickable].check` was refused at load; before the step
  and after the fix, neither. The decline now asks for type parameters; the row
  `a_spec_with_rule_members_and_no_type_parameter_keeps_its_test` drives it.
- **Fixed: one unread argument unnamed a marker's whole type** where the dictionary was read for
  a parameter read or a fact key. The shared reader now unnames that argument alone
  (`Marker[T = ?t]`); the run-time test still refuses it.
- **Fixed:** a refusal's text held a run of spaces (a lost line continuation).
- **No change: the run-time reader does not walk the substitution.** A marker's dictionary built
  from a generic operation's evidence reaches the test whole: `fwd[Y]`, holding `TypeValue[T =
  Y]`, calls `countAt[X = Marker[T = Y]]`, and `Wrap[T = X].el` answers `tag` alone at `Y =
  Int64` (row `a_generic_operations_evidence_builds_a_markers_dictionary`; with the run-time read
  backed out by hand it answers none). A rule cannot cite a marker over its sort's parameter: it is
  refused at load, before the step as after (`c110`, MEASURED on both builds).
- **No change: a sort whose own values come from a provision at itself alone** takes the new test
  where it has type parameters. That arm requires its chain to declare no operation, so its values
  are those of the sorts that require it, as a marker's are.

FOUND, NOT THE STEP'S: the refusal of that citation says "`A`, which no column of `go` carries"
where a column of `go` is at `A`; the column carries `A`'s `SortDomain`, and the marker asks
for its `TypeValue`.

RE-MEASURED after the commit (2026-12-12, probes `rustland/target/s3b6/probes/d/d20`–`d35`, both
builds alike unless said): the explanation above is WRONG — the marker is not the cause. In `sort
Fwd` with `sort A = ?`, over `fact vals("i", 1)` and `fact vals("s", "a")`:

- `rule goWhole(?a: A) :- Wrap.el(?a)` and `rule goBracket(?a: A) :- Wrap[T = A].el(?a)` load: the
  goal passes the column itself.
- `rule goOther(?a: A, ?t) :- vals(?t, ?x), Wrap[T = A].el(?x)` is refused at load, "`goOther`
  cites `el` at its sort's parameter `A`, which no column of `goOther` carries … type a column of
  `goOther` at `A`, or cite `el` at a closed type". The same with `requires SortDomain[T = A]` on
  `Fwd` (`d30`), at `Option[T = A]` (`d31`), at `Marker[T = A]` with `requires TypeValue[T = A]`
  (`d32`, c110's shape) or `requires SortDomain[T = Marker[T = A]]` (`d33`). A `require
  TypeValue[T = A]` in the body is refused: `require` names a parameter the rule's head
  introduces (`d22`). Cited at a closed type, `Wrap[T = Marker[T = Int64]].el(?m)`, it loads and
  answers `tag` (`d24`).
- kernel-language §5.3 (the paragraph "A rule holds the `SortDomain` of each type variable its
  typed columns name"): "At the rule's sort parameter, which no column carries: type a column at
  it, or cite the goal at a closed type." `goOther` has the column, so by the spec it loads; the
  refusal and its repair contradict the program. The refusal is chosen in
  `typing::rule_goal_routes::unheld_at_goal` (`UnheldGoal::SortParam`), where
  `callers_own_domain` finds no `SortDomain` read of the caller at `A`: a column at the sort's
  parameter installs none, and the goal is passed one only where it passes the column whole.
  Pinned today only where no column names the parameter
  (`wi_dapcn_s35d_refused_at_load_test`, `counted`).

DECIDED (user, 2026-12-12, "Fix it before 6c"): fixed as a step of its own before 6c, "S3b.6b+"
below.

FOUND WHILE MEASURING IT, both builds alike (the first is the cause of the second, see S3b.6b+):
- a column at `Marker[T = A]`, cited through the bracket, `Fwd[A = Int64].go(5, ?m, ?t)` (`d25`),
  answers `tag` CONDITIONALLY, "the type of a typed column is open where its value `tag(n: 1)` is
  checked: no citation passed it"; at `Option[T = A]` (`d26`), and at a rule's own parameter
  (`rule go2[B](?b: B, ?m: Marker[T = B], ?t)`, `go2[B = Int64](5, ?m, ?t)`, `d28`), the answer is
  definite.
- a rule's own parameter cannot be written in a goal's bracket in its body: `rule goB[B](?b: B,
  ?t) :- vals(?t, ?x), Wrap[T = B].el(?x)` is refused, "unresolved name 'B'" (`d29`), where
  §5.3 says the parameter "is rigid in the rule's body, as a sort's parameter is in a member".

## S3b.6b — the gate (2026-12-12)

After the review's fixes, nothing switched:

- `scripts/test.sh` (the workspace, optimized, shared base): 13 546 passed, 0 failed, 26 ignored,
  36 binaries.
- `scripts/families.sh`: every family passes; no verdict line moved.
- `ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p anthill-core`: 12 451
  passed, 0 failed, 9 ignored; the recipe observed is TWO-STEP.

## S3b.6b — the spec text (AGREED 2026-12-12, each item "Apply as shown")

**1. §5.3, a sort with no constructors** (~3187). AGREED (user, 2026-12-12, "Apply as shown",
after the questions recorded below) and applied to kernel-language §5.3, as the text below reads.
Now:

> Other sorts with no constructors have no domain yet.
> They are a spec, a sort whose own operation returns or receives its value,
> an opaque sort, and a sort with a type parameter.
> A requirement of their domain cannot be supplied,
> so a citation at one is refused at load.
> A later load that declares an operation on such a sort is refused.
> Declare the operation in the load that declares the sort.

Proposed:

> A sort with no constructors and one or more type parameters tests the whole type, if no operation is declared on it.
> Its name alone is not enough: `Marker[T = Int64]` and `Marker[T = String]` are two types with one name.
> So the test reads each parameter too.
> With `sort Marker sort T = ? end`, `sort Tag requires Marker[T = Int64]` and `sort STag requires Marker[T = String]`,
> `rule p(?x: Marker[T = Int64]) :- true` accepts `tag(n: 1)`.
> It refuses `stag(s: "a")`, and waits on an unbound value.
> The kernel derives `Marker provides SortDomain[T = Marker[T = T]] :- TypeValue[T = T]`.
> So the dictionary holds the type of each parameter.
> `check` and `fill` build the whole type from it, and test the value at that type.
> A function type is tested the same way, though `Function` declares `apply`.
> Its values are function values, and the test reads their type.
> The kernel derives `Function`'s provider over `A`, `B` and `E`.
> `SortDomain[T = (Int64) -> Int64].check(?f)` holds at `inc`.
> It does not hold at `shout`, a `(String) -> String`, or at `boom`, which raises `Error`.
> A type whose parameter has no `TypeValue` builds no dictionary.
> So a column at `Marker[T = Term]` keeps its conformance guard alone.
>
> Other sorts with no constructors have no domain yet.
> They are a spec, a sort whose own operation returns or receives its value, and an opaque sort.
> A sort with type parameters and a rule member is a spec too.
> Its members run through its provider's dictionary.
> A type constructor such as `Concat` has none either.
> A type written with it reduces to another type, which the test does not compute.
> A requirement of their domain cannot be supplied,
> so a citation at one is refused at load.
>
> A later load that declares an operation on a sort with either test is refused.
> Declare the operation in the load that declares the sort.

Shown to the user in detail (2026-12-12), with "under the same condition" written out as above.
The user asked why `Function` differs; the reason now stands in the text ("Its values are function
values, and the test reads their type") where it said only "though it declares `apply`". Back-out
[U], `Function` declined for its `apply`, is what the text rules out: a field at `(Int64) -> Int64`
lets every function value through, and the written `check` and a call's `requires SortDomain[T =
X]` at an arrow are refused at load.
The examples, run on the step 6a build (`3ffbf72dc`) and on this one (probes
`rustland/target/s3b6/probes/d/d3`–`d6`, given `tag(n: 1)` and `stag(s: "a")`, and `inc`, `shout`
and `boom`):

| the program writes | step 6a | step 6b |
|---|---|---|
| `rule p(?x: Marker[T = Int64]) :- true` | `tag` | `tag` |
| a field, `entity holder(m: Marker[T = Int64])` | `tag`, `stag` | `tag` |
| `SortDomain[T = Marker[T = Int64]].check(?x)` | refused at load | `tag` |
| `p(?x)`, `?x` unbound | conditional | conditional |
| `rule q(?f: (Int64) -> Int64) :- true` | `inc` | `inc` |
| a field, `entity handler(f: (Int64) -> Int64)` | `inc`, `shout`, `boom` | `inc` |
| `SortDomain[T = (Int64) -> Int64].check(?f)` | refused at load | `inc` |

The user then asked why such a sort has a type parameter, "One or many? Or zero?". The text said "a
type parameter" and named the kind "a marker", which reads as exactly one, and as required. It now
says "one or more", says why the parameters matter, and gives the kind no name. Zero parameters is
the paragraph above it (`Base`), which step 6b does not change. Measured the same way (probes
`d7`–`d9`; `Boom requires Base` and `Other` does not; `IS requires Pair2[A = Int64, B = String]`,
`SI requires Pair2[A = String, B = Int64]`):

| the program writes | step 6a | step 6b |
|---|---|---|
| `rule p0(?x: Base) :- true` | `boom` | `boom` |
| a field, `entity holder0(m: Base)` | `boom` | `boom` |
| `SortDomain[T = Base].check(?x)` | `boom` | `boom` |
| `rule p2(?x: Pair2[A = Int64, B = String]) :- true` | `is` | `is` |
| a field, `entity holder2(m: Pair2[A = Int64, B = String])` | `is`, `si` | `is` |
| `SortDomain[T = Pair2[A = Int64, B = String]].check(?x)` | refused at load | `is` |

DONE (2026-12-12): the 6b test file had no row at a sort the program declares with two parameters
(`Function`'s three and `HK`'s one higher-kinded were the rows that reached more than one).
`a_sort_with_two_parameters_tests_each_in_its_order` is that row: a column, a field and the
written test at `Pair2[A = Int64, B = String]`, each answering `intStr` alone of `intStr` and
`strInt`. Its controls, measured through the CLI over the probes above:
- before step 6b (the 6a build): the field answered both and the written test was refused at load,
  so the row fails; the column answered the first alone, by design;
- with the dictionary's two parameters read in reverse order (`read_whole_type_test_dictionary`,
  by hand, reverted, the file restored from a copy and the CLI rebuilt): the column and the written
  test answered the second alone, so the row fails at its first assertion, as do `checkFS` and
  `passFLS` (`Function`'s `A` and `E` trade places); the field answered the first, by design — a
  field is tested through its type, not the dictionary.

With the reader restored, the selection `wi_v69ps wi_hwd8a wi_dapcn wi_8dxvk wi_9wvt7 wi_411a7
wi_5cdn5 wi_n31xx` (debug): 488 passed, 0 failed. The changes since the gate are this row, the
spec text, and a comment in `type_value_derive.rs`; no line of the product's code.

**2. §5.3, a citation's dictionary** (~3528). AGREED (user, 2026-12-12, "Apply as shown") and
applied to kernel-language §5.3, as the proposed text below reads. Now: "If that type has no domain — a function
type, a sort whose domain is declined — the citation passes the type itself, and the fill only
checks that a value conforms." Proposed, in short sentences (it named "a marker" until the user
asked how many parameters one has, 2026-12-12; item 1 no longer names the kind):

> If that type has no domain, the citation passes the type itself.
> The fill then only checks that a value conforms.
> A sort whose domain is declined has none.
> A type whose parameter has no `TypeValue` has none either: `Marker[T = Term]`, `(Term) -> Int64`.

What it describes, measured on the step 6a build and this one (probe
`rustland/target/s3b6/probes/d/d14`, `Wrap`'s `rule el(?x: T) :- true` cited over `inc`, `shout`,
`boom` and `tlen(x: Term) -> Int64`): `Wrap[T = (Int64) -> Int64].el(?f)` answers `inc` on both,
and `Wrap[T = (Term) -> Int64].el(?f)` answers `tlen` on both. The answers do not move: what moves
is what the citation passes, a dictionary at the first where it passed the type itself, which
`el`'s test reads alike. The 6b file's `a_rule_for_every_type_checks_a_marker_through_its_callers_dictionary`
holds the same at a marker (`passTW`, at `Marker[T = Term]`, the type passed itself).

**3. §8.4, `type_value` at an arrow** (~4550). AGREED (user, 2026-12-12, "Apply as shown") and
applied to kernel-language §8.4, as the proposed text below reads. Now: "…; and `type_value[T = (Int64) -> Int64]()`,
since an arrow has no instance. A tuple's instance is derived from its components':
`type_value[T = (a: Int64, b: String)]()` is `(a: Int64, b: String)`, and `type_value[T = (Int64,
(Int64) -> Int64)]()` is refused at its arrow." Proposed, in short sentences (2026-12-12; the
new sentences say "`TypeValue` provider" where the paragraph around says "instance", which the
vocabulary decision of 2026-11-22 keeps out of new text; the tuple sentence keeps its own):

> …; and `type_value[T = (Term) -> Int64]()`, since `Term` has no `TypeValue`.
> An arrow is the `Function` application it is (§4.4).
> So its `TypeValue` provider is `Function`'s, derived where each part has one.
> `type_value[T = (Int64) -> Int64]()` is `Function[A = Int64, B = Int64]`, whose `E` is `{}`.
> An effect row has one where each of its effects has one.
> `{}`, the empty row, has one.
> A tuple's instance is derived from its components': `type_value[T = (a: Int64, b: String)]()`
> is `(a: Int64, b: String)`, and `type_value[T = (Int64, (Term) -> Int64)]()` is refused at `Term`.

Driven by `wi_411a7_tuple_type_value_test`: `a_tuple_holding_an_arrow_answers_its_type` (an arrow
alone and inside a tuple equal `Function[A = Int64, B = Int64, E = {}]` and `Function[A = Int64, B
= Int64]`; an arrow from `String`, and one raising `Error[String]`, do not), and
`a_component_without_an_instance_is_named` (the refusal names `Term`, met inside an arrow, a tuple
or a list); the 6b file's `atRow` (a row holding `Error[T = String]`).

**4. §8.4, the structural former** (~4554). AGREED (user, 2026-12-12, "Apply as shown") and
applied to kernel-language §8.4, all three edits as below. Reworded 2026-12-12 in short sentences, with no new
"instance", and (b) names the case as it now is, a type argument that has none, where it named an
arrow:
- (a) after "…there the refusal names the component that has none.", add:
  > An arrow is `Function`'s application, and has its `TypeValue` and `SortDomain`.
  > Each holds where every part of the arrow has a `TypeValue`.
  > Where a part has none, the refusal names that part.
  > No other provision is derived at an arrow.
- (b) "for these two the same holds at a sort with an arrow among its type arguments (`Option[T =
  (Int64) -> Int64]`)" → "… at a sort with a type argument that has none (`Option[T = (Term) ->
  Int64]`)".
- (c) `Error.reify` "and at an arrow payload it is refused at the call" → "and at a payload with no
  `TypeValue`, such as an arrow over `Term`, it is refused at the call"; `Error.raise` "so a raise
  at an arrow payload is refused at the raise" → "so a raise at such a payload is refused at the
  raise"; and after "(§8.7).", add:
  > At an arrow whose parts have a `TypeValue`, both load.
  > A raised `lambda (x: Int64) -> x + n` is caught by a boundary at `(Int64) -> Int64`.
  > A boundary at `(String) -> Int64` lets it pass.

Driven by: `wi_5cdn5`'s `a_raise_at_a_former_with_no_instance_is_refused_at_the_raise` (an arrow
over `Term`, and `Option[T = (Term) -> Int64]`, refused at the raise naming `Term`; a raise at
`(Int64) -> Int64` and at `Option[T = (Int64) -> Int64]` loads) and `a_raised_arrow_is_caught_at_its_type`
(`caughtFn(5)` is `15`; the inner boundary at `(String) -> Int64` lets it pass and the outer
catches it, `"outer"`); `wi_n31xx`'s refusal of `Error.reify[T1 = (Term) -> Int64]` naming `Term`,
and `a_boundary_at_an_arrow_lets_another_label_pass`; `wi_411a7`'s `PartialEq` at an arrow,
refused (no other provision).

**5. `type_value_derive.rs`'s module doc**: AGREED (user, 2026-12-12, "Apply as shown") and
applied. "An arrow has none." → reworded 2026-12-12 with no new
"instance", and naming where the effect row's comes from (this module has no case for `Function`:
its row is derived as any sort's, and step 6b changed nothing here):

> An arrow is the `Function` application it is (kernel-language §4.4), so its `TypeValue`
> provider is `Function`'s row, derived here as any sort's. The effect row at its `E` has its
> own, built from its effects' by the resolver (`typing::synth`'s `row_type_value_instance`).

## S3b.6b+ — a rule of a sort at its sort's parameter, measured (2026-12-12)

Decided with the user (2026-12-12, "Fix it before 6c"): the refusal of a goal at a sort's parameter
where a column of the clause is at it, found in 6b (`c110`), is fixed as a step of its own before
6c. Probes `rustland/target/s3b6/probes/d/d20`–`d40`; the 6a build and the 6b build answer alike
throughout.

**The cause.** `typing::rule_goal_routes::caller_slot_at` tells which frame slot a type the goal is
at stands for by meeting each typed head column's bound with the type the clause's typing stamped
on the column's variable — on its FIRST LEAF IN THE BODY (`clause_var_stamps`). A column whose
variable the body never uses has no stamp, and its parameter no slot. So `callers_own_domain` finds
no `SortDomain` read at `A`, though the column's own read is there, and `unheld_at_goal` refuses
with `UnheldGoal::SortParam`. MEASURED (`d36`): with `?a <=> ?a` or `Wrap[T = A].el(?a)` put in the
body, `goOther`'s program loads, and `Fwd[A = Int64]` answers `"i"` alone, `Fwd[A = String]` `"s"`
alone. A sort's parameter is its canonical variable wherever the typing names it, and the frame
holds that variable at the parameter's slot (`sort_param_slots`), so the slot can be read off the
frame without a stamp. `caller_slot_at` is called at nine sites, and through `caller_param_at` (a
rule's own parameters) at six more: the goal routes, the guard routes, the sort's requirements
handed on, `rule_requirements`' composed dictionaries.

**A goal at a whole-type test over the caller's variable** (`Wrap[T = Marker[T = A]].el(?m)`) is
routed nothing, and that is silent: `domain_dictionary_over` builds no dictionary at a whole-type
test with a variable (6b: its dictionary reads the variable's `TypeValue`, a column's reads are
`SortDomain`s), `stamped_type_route` answers `NoGuard`, and `unheld_at_goal` refuses only a
variable the caller holds no `SortDomain` at. MEASURED:

- `d37` (c110's program with `?a <=> ?a` in the body, `Fwd` requiring `TypeValue[T = A]`) loads,
  and `Fwd[A = Int64].go(5, ?t)` answers `"i"` and `"s"`, each CONDITIONAL, "apply_check: the type
  of a typed column is open where its value `tag(n: 1)` is checked: no citation passed it" — `el`'s
  check, at a type nobody passed.
- `d25`/`d39` (a column `?m: Marker[T = A]` beside the goal, with or without `requires TypeValue[T =
  A]`) answer `tag` at `Int64` and `stag` at `String`, conditional, for the same reason: `go`'s own
  column passes the guard, `el`'s check waits. Without the goal (`d40`) both answers are definite.
  So the second finding above is this one.
- at `Option[T = A]` (`d38`, the column used in the body) the goal is routed, and the answers are
  definite: `Option`'s domain is built from `A`'s `SortDomain`, which the column holds.

Fixing the slot alone turns c110's refusal into `d37`'s conditional answers.

**What the spec says** (kernel-language §5.3, the paragraph from "a rule-body call or goal needs is
supplied as an operation call's is"): at an instance that names a type a head column reaches, a
requirement is supplied "by the requirements the clause declares, directly or through a
conditional provision; the clause is refused where none supplies it", and "A rule of a sort holds
the requirements its sort states … at the sort's own parameters, and at an instance built of them".
6b's derived provision `Marker provides SortDomain[T = Marker[T = T]] :- TypeValue[T = T]` is such a
conditional provision. So with `requires TypeValue[T = A]` on `Fwd`, `go` holds `TypeValue[T = A]`
and the goal at `Marker[T = A]` is supplied through the provision; without it, the goal is refused
at load, naming the requirement. The machinery that composes a requirement from the sort's
requirements through provisions is `rule_requirements::composed_from_sort_requirements`, used today
for a call's requirement in a rule body.

**Still open, not this step's:** a rule's own type parameter written in a goal's bracket in its body
is refused, "unresolved name" (`d29`: `rule goB[B](?b: B, ?t) :- vals(?t, ?x), Wrap[T = B].el(?x)`).

DECIDED (user, 2026-12-12, "Include it"): the goal at a whole-type test over the caller's variable
is this step's too. With `requires TypeValue[T = A]` on the sort, `go` holds `TypeValue[T = A]` and
the goal at `Marker[T = A]` is supplied through 6b's derived provision; without it, the goal is
refused at load, naming the requirement.

## S3b.6b+ — built, measured (2026-12-12)

Built (uncommitted):

- `rule_goal_routes::caller_slot_at` reads a parameter of the clause's sort off the frame
  (`sort_param_slots`), not off a body stamp.
- A goal at a whole-type test over a type of the clause's is routed: `domain_dictionary_over`
  takes a third builder, for a whole-type test, and `stamped_type_route` gives it one that lays the
  test's dictionary out (`relation::whole_type_test_dictionary_term`, the layout 6b's citation route
  writes, now shared) from each argument's `TypeValue`: a variable's the clause's read of it
  (`callers_own_type_value`: its own guard, or the requirement its sort states, read for the goal by
  `install_sort_requirement_reads` through `type_values_handed_on`), a closed argument's built at
  load (`relation::ground_type_value_route`). The column builders give none, as before.
- Where no `TypeValue` is held, the goal is refused at load: `UnheldGoal::SortParamTypeValue` at a
  parameter of the sort ("whose domain reads its sort's parameter `A` as a type: it is built from
  `A`'s `TypeValue`, and `Fwd` requires none … add `requires TypeValue[T = A]` to `Fwd`, or cite
  `el` at a closed type"), `UnheldGoal::TypeTest` otherwise (a parameter the head introduces, or an
  argument with a variable inside a type of its own, `Marker[T = Option[T = A]]`).

MEASURED, the 6b build (`dbca89c51`) against this one, `Fwd[A = Int64]` / `Fwd[A = String]`:

| probe | the program | 6b | now |
|---|---|---|---|
| `d34` | `go(?a: A, ?t) :- vals(?t, ?x), Wrap[T = A].el(?x)`, `?a` unused | refused, SortParam | `"i"` / `"s"`, definite |
| `d30` | `d34` with `requires SortDomain[T = A]` | refused, SortParam | `"i"` / `"s"`, definite |
| `d31` | the goal at `Option[T = A]` | refused, SortParam | `"i"` / `"s"`, definite |
| `d27` | `d31` without the requirement | refused, SortParam | `"i"`, definite |
| `d20` | the goal at `Marker[T = A]`, `requires TypeValue[T = A]` | refused, SortParam | `tag`, definite |
| `d32` | `d20` over `markers`, both types | refused, SortParam | `"i"` / `"s"`, definite |
| `d37` | `d32` with `?a <=> ?a` in the body | conditional, "open" warning | `"i"` / `"s"`, definite |
| `d39` | a column `?m: Marker[T = A]` too | conditional, "open" warning | `tag` / `stag`, definite |
| `d21` | `d20` without `requires TypeValue` | refused, SortParam | refused, names `requires TypeValue[T = A]` |
| `d23`, `d25` | `d21` with a column `?m: Marker[T = A]` | conditional, "open" warning | refused, names `requires TypeValue[T = A]` |
| `d33` | `requires SortDomain[T = Marker[T = A]]` on `Fwd` | refused, SortParam | refused, names `requires TypeValue[T = A]` |
| `d24`, `d26`, `d28`, `d36`, `d38`, `d40` | (the controls) | as now | unchanged |

The warning `value assigned to t is never read` at `kb/load.rs:19727` is the committed tree's too
(the 6b build prints it).

**FOUND WHILE MEASURING: a sort's own `SortDomain` requirement supplies no goal of its rule.**
`d42`: `sort Fwd` with `A` and `requires SortDomain[T = A]`, `rule go(?t) :- vals(?t, ?x), Wrap[T =
A].el(?x)` — no column at `A`. Both builds refuse it: "`go` cites `el` at its sort's parameter `A`,
which no column of `go` carries, so no citation of `go` passes a `SortDomain` there … type a column
of `go` at `A`, or cite `el` at a closed type". `d43` (no requirement) is refused alike. So is `d33`,
whose sort states the very dictionary the goal needs. The spec reads both ways: §5.3's "A rule of a
sort holds the requirements its sort states, as the sort's operations do" says the rule holds it
(an operation of the sort does: "The same holds at the operation's sort's parameter"); the later
"A rule holds the `SortDomain` of each type variable its typed columns name … At the rule's sort
parameter, which no column carries: type a column at it, or cite the goal at a closed type" names
no requirement of the sort. `TypeValue` is now held from the sort; `SortDomain` is not.

**Asked by the user (2026-12-12): "Why we need column of type A?", "Where you see contradiction in
spec", and "requires SortDomain[A] not needed -- all A have sort-domains".** Measured for the answer
(probes `d44`–`d47`, both builds):

- WHY A COLUMN: a citation fills the clause's frame, and a provider rides a frame slot. A parameter
  of the clause's sort has a slot only where a typed head column names it, or a `check` reads it
  (`rule_goal_routes::sort_param_slots`: "A parameter neither names has none"). The language does
  not need it — `Fwd[A = Int64].go(?t)` fixes `A` in its bracket. What a column adds: the caller may
  leave `A` unwritten, `Fwd.go(5, ?t)` answers `"i"` (`d44`, this build; 6b refused it).
- `d45`: `requires TypeValue[T = A]` on `Fwd` and NO column at `A` — refused on both builds with the
  SortParam text (which names `SortDomain`). So the `TypeValue` route built above needs a column at
  `A` too.
- `d46`: an OPERATION of `Fwd`, `countEl() = Wrap[T = A].el.takeN(5).length()`, with `requires
  SortDomain[T = A]` on the sort, loads; `d47`, the same without the line, is refused: "write
  `requires SortDomain[T = A]` on `countEl`". An operation of the sort needs no argument at `A`.
- THE SPEC, re-read: §5.3 line 2957 ("at an instance that names a type a head column reaches, by
  the requirements the clause declares") and line 3542 ("A rule holds the `SortDomain` of each type
  variable its typed columns name … At the rule's sort parameter, which no column carries: type a
  column at it, or cite the goal at a closed type") both need a column; line 2966 ("A rule of a sort
  holds the requirements its sort states, as the sort's operations do … at the sort's own
  parameters") names none, and an operation of the sort needs none. That is the whole tension —
  not two sentences that say opposite things (the earlier note overstated it). §8's "One principle,
  two engines" (line 6844) marks this very piece unfinished: "What is still open is the instance of
  the sort's parameter itself — its domain — which will travel the same way
  (`docs/design/060-implementation.md` §7.3)".
- The user's rule contradicts the spec's text for OPERATIONS: line 3503 ("Without the requirement,
  the citation is refused at load (WI-20260911-5G28A)") and line 3538 ("Its repair is `requires
  SortDomain[T = X]`"). Every closed type has something to pass (line 3528, "If that type has no
  domain, the citation passes the type itself"), but inside `countAt[X]` `X` is a name: the provider
  still travels from the call that knows the type. Dropping the line means the typer adds that slot
  where a body needs it and each caller fills it — from its bracket, or from a slot of its own.

**Asked by the user: why does a sort's parameter get a slot only from a column?** No rule of the
language says so; it is how the frame was built. WI-20260911-5G28A's S1 opened the enclosing
sort's parameters for one citation to TYPE its columns (`relation::open_citation_params`: "every
parameter a column type mentions gets a fresh variable"; the defect it fixed was `Wrap[T =
Colour].dom` typed against the sort's shared `T`). A parameter no column mentions had nothing to
type. The providers were later hung on the slots that existed. The one alternative measured — a
trailing head argument per sort parameter — was rejected for its ARITY (060-implementation.md §7.3,
2026-09-12: 13 tests red, the stdlib clauses under `Set.eq`, `Set.subset`, `Set.contains`,
`Lattice.less` and the spec-op dispatch bridge build goals at the written arity); the provider
channel rides beside the goal and changes no arity. And 077 S3b step 2 already takes the
parameter into the frame with no column, for a `check` at it in a rule body
(`block_members::lower_parameter_check_goal`: `Wrap[T = Bool].isT(true)` over `rule isT(?x) :-
SortDomain[T = T].check(?x)`). A goal at the parameter (`Wrap[T = A].el(?x)`) was not given the same.

**The user's rule (2026-12-12): "We have search for requirements from a complete place."** Read
as: a provider is searched where the type it is for is complete — every variable in it fixed —
and passed down from there; code generic over the variable in between declares nothing. In the
probes the complete place is the citation `Fwd[A = Int64].go(?t)`: `el`'s `Marker[T = A]` is
`Marker[T = Int64]` there, `SortDomain[T = Marker[T = Int64]]` is searched there, and `go` passes it
on, with no column at `A` and no `requires` line — one path for `A`, `Option[T = A]` and
`Marker[T = A]`, in place of the `TypeValue` composition built above. A place where the type is
never complete (`Fwd.go(?t)`, nothing fixing `A`) is refused, as today. Not yet confirmed by the
user as so read.

**The user (2026-12-12): "Why A should be differ from Pair[A,B] or from Int64", and "In all cases,
we perform search and find dictionary or from requirements or as global."** One search for every
type: the requirements the code holds, else the global provisions, a provision's conditions
searched the same way. `Int64`, `A` and `Pair[A, B]` differ only in where the search succeeds. Open
for the user: what a search inside generic code that finds nothing does — hand the search to the
caller with no line written (for `SortDomain`, which every complete type answers: its domain, or the
type itself, kernel-language line 3528), or stay a load error naming the line (for a spec only some
types have, `WeakOrd`, `TypeValue`).

DECIDED (user, 2026-12-12): "We can make exception for SortDomain and say, that rule implicitly
require SortDomain. When operation use rule, it should require SortDomain." So:

- A RULE needs no line for a `SortDomain`: where a goal of it needs the `SortDomain` of a type the
  rule does not hold one at, the rule takes it implicitly, and each citation passes it at the type
  the citation fixes — built from the provisions at a complete type, passed on from a rule citing at
  its own type, from an operation's requirements at an operation's type variable.
- An OPERATION writes it: one that cites a rule at its own type variable holds `requires
  SortDomain[T = …]` there, or is refused at load naming the line, as now (`d47`).
- The `TypeValue` composition built above (a `requires TypeValue[T = A]` the sort states, the
  refusal naming it) is replaced: `go` over `Marker[T = A]` takes `SortDomain[T = Marker[T = A]]`
  whole, and `Fwd[A = Int64].go(?t)` passes `Marker[T = Int64]`'s.

## S3b.6b+ — the implicit `SortDomain`, built (2026-12-13)

The `TypeValue` composition built above is backed out (its diff kept in
`rustland/target/s3b6/abandoned/typevalue-route.diff`), and the user's rule is built in its place.
The user (2026-12-12): "we can think about requirements as a columns which should be filled". So a
rule's implicit `SortDomain` is a hidden column of the clause, and each citation fills it as it
fills a typed column.

- **The read.** `install_sort_requirement_reads` (`rule_goal_routes`) asks, for each goal of a
  clause and each read of the goal's callee, at what type the goal needs the callee's `SortDomain`
  (`implicit_domain_need`). That is the type the goal puts a callee's parameter read at
  (`stamped_param_at`), or the type of a callee's own implicit read at the goal
  (`domain_type_at_goal`). Where nothing the clause holds builds it (`stamped_type_route` answers
  `NoGuard`), and a citation of the clause fixes each variable in it, the clause takes a read:
  `find_dictionary(SortDomain[T = τ], SortDomain, out: ?#d, domain_type: true)`, τ in the
  clause's frame (`add_domain_type_read`). A variable a citation fixes is a parameter of a sort
  that encloses the clause, or one a column of the clause reaches (`citation_fixes`). A parameter
  of the clause's sort that no column carries is taken into the frame first, as step 2 takes it
  for a `check` at it. To a fixed point, as a read the sort states is handed on.
- **One read per variable, where a type's domain is built from its variables'.** At
  `Option[T = A]`, a tuple over `A`, or a sort with constructors at `A`, the clause reads at `A`,
  and the goal's dictionary is built from that read as a typed column's is
  (`implicit_domain_needs`, `missing_domain_vars`). A whole-type test (`Marker[T = A]`) is built
  from no variable's `SortDomain`, so the clause reads it whole.
- **What fills it.** A citation fills the read at the type it fixes. At a complete type, the
  dictionary is built at load from the provisions: `relation::domain_type_citation_route` for an
  operation body or a bracketed goal, `stamped_type_route` for a rule goal. A goal of a rule at its
  own type passes its own read on (`callers_domain_type_read`, and `callers_own_domain` for a read
  at a variable). At an operation's type variable, the operation's requirement fills it, or the
  operation is refused naming the line, as before (`d47`).
- **At run time** the read runs as no goal (`resolve::is_routing_only_read`):
  `bind_citation_reads` binds its `out` from the citation's slot, as for a parameter read.
- **A citation that fixes nothing is refused at load.** `rule bare(?t) :- Fwd.go(?t)`, outside the
  sort, with nothing fixing `A`: "`go` takes the `SortDomain` of a type that names `Fwd`'s `A`, and
  nothing at the goal fixes it: write it in the goal's bracket, `Fwd[A = …].go(…)`" (`d53`).
- **A recursion at a larger type** (`rule poly(?t) :- Fwd[A = Option[T = A]].poly(?t)`) cites
  its own relation at another substitution of `A`. Its reads are not the clause's own, so it is routed as any
  goal (`keeps_its_instance`): it fills `poly`'s read at `Option[T = A]`, built from the clause's
  read at `A` (`d55`). Over a whole-type test (`Wrap[T = Marker[T = A]].el(…)` in the base clause,
  `d56`) each citation needs the `SortDomain` of a deeper type, with no end. A need deeper than
  `MAX_IMPLICIT_DOMAIN_DEPTH` (32) is taken by no read, and the goal is refused at load,
  `UnheldGoal::Grows`: "a type that grows with each citation of a recursion at a larger type".
- **An equation takes no implicit read.** The pre-pass skips it, as before: an equation holds a
  `SortDomain` only by its condition's `require` (decided with the user 2026-12-08). Its refusal
  is unchanged.

**Found while building, fixed in this step:**

- A goal with no bracket on a relation of the clause's own sort (`rule counted(1) :- dom(?w)` in
  `sort Pair[T]`). The clause's typing opens the callee's parameters fresh at each goal, so the
  goal's stamp put `dom`'s `T` at a variable no citation fixes, and `counted` took no read and was
  refused as before. Such a goal stands at the clause's own parameters (`sibling_param_at`, through
  `param_at_goal`): the callee's parameter is the clause's own. Not where the variable is the type
  of a head column the clause leaves open (`open_column_of`): such a column is refused as left
  open, as decided in S3.5d (`againOr`, `inner`, row (g)'s `again`), and stays so.
- The check of a citation's cited clause (`relation::refuse_goals_left_free`, S2) read a parameter
  of the cited sort that no column names as free: `Fwd[A = Int64].go` from an operation was
  refused, "type parameter 'T' of `Wrap` is not determined at this citation of `go`", the goal
  `Wrap[T = A].el(?x)` read with `A` open. It reads what the citation writes for it now
  (`subst_with_unopened`). The same check reads a bracket-less goal on the cited clause's own sort
  at the clause's own parameters, where no head column reaches the parameter, as the routing does.
- An operation's citation at a whole-type test over its own type variable (`Fwd[A = X].goM`,
  `goM`'s read at `Marker[T = X]`) routed nothing, and failed at run time: "the type of a typed
  column is open where its value `tag(n: 1)` is checked". `relation::domain_route_at` routes it
  now: the operation's `requires SortDomain[T = Marker[T = X]]`, else the provisions from what it
  holds (`Marker`'s, from `TypeValue[T = X]`), else a refusal at load naming the line.
- A recursion at a larger type with no column at the parameter was taken for the clause's own
  (`keeps_its_column_types` reads columns alone), and handed the clause's reads on at the wrong
  type: `keeps_its_instance`.

MEASURED, the 6b build (`dbca89c51`) against this one, on the probes of this step (`d1`–`d56`,
126 queries; `rustland/target/s3b6/`): every answer of `d1`–`d48` that differed is in the tables
above. Of `d49`–`d56`:

| probe | the program | 6b | now |
|---|---|---|---|
| `d49` | `go`, `goO`, `goM` at `A`, `Option[T = A]`, `Marker[T = A]`, no column, cited through a rule of the sort and from outside | refused, SortParam | `"i"` / `"s"`, definite |
| `d50`, `d51` | `Fwd[A = B].goM` in `sort Outer` (`B` its parameter), without and with columns | refused | `"i"` / `"s"`, definite |
| `d52` | a bracket at the caller's parameter on a callee that needs no `SortDomain` | `"i"` / `"s"` | unchanged |
| `d53` | `rule bare(?t) :- Fwd.go(?t)`, outside the sort | refused, SortParam | refused, "nothing at the goal fixes it: write it in the goal's bracket" |
| `d54` | a rule's own type parameter in a goal's bracket | "unresolved name 'X'" | unchanged (still open, see `d29`) |
| `d55` | a recursion at `Option[T = A]` | refused, SortParam | `"i"`, the search truncated (the recursion has no end) |
| `d56` | the same over `Marker[T = A]` | refused, SortParam | refused, "a larger type than its own" (reworded 2026-12-13, below) |

Operations (`probes/o`): `cnt[X] requires SortDomain[T = X]` citing `Fwd[A = X].go` answers 1;
without the line it is refused naming it. `cntM[X] requires SortDomain[T = Marker[T = X]]` citing
`goM` answers 1; without the line, or with `SortDomain[T = X]` alone, it is refused naming
`SortDomain[T = Marker[T = X]]`. A closed citation from an operation answers.

## S3b.6b+ — back-outs (MEASURED 2026-12-13)

One build, one switch per part (`S3B6P_BACKOUT`), removed after. The testset: `wi_dapcn_s35d`,
`wi_atvc1`, `wi_dapcn_s2_`, `wi_d5wfq`, `wi_v69ps` (175 tests, all passing with no switch).

| switch | what it backs out | fails |
|---|---|---|
| [I] | no implicit read taken | the five rows of `wi_v69ps_s3b6p`; s35d's, atvc1's and s2's rows that now answer |
| [S] | a bracket-less goal of the clause's own sort read at its stamp | s3b6p's bracket-less row; s35d's `counted`; atvc1's `counted`; s2's `bare` |
| [G] | the same goal, in the check of a cited clause | s3b6p's bracket-less row (its operation); s35d's and atvc1's `counted` (cited from an operation) |
| [K] | a recursion at a larger type taken for the clause's own | s3b6p's growing recursion (it loads) |
| [W] | a type built from its variables' domains read whole | s3b6p's recursion at `Option[T = A]` (refused, it grows) |
| [U] | a parameter no column names left free in the check of a cited clause | s3b6p's operation row |
| [O] | an operation's whole-type test not routed | s3b6p's operation row |
| [D] | no bound on an implicit read's type | by hand: `anthill load d56` does not end (killed at 20 s) |

## S3b.6b+ — the review (2026-12-13)

`/code-review high` over the change found seven things. What was done with each:

1. **A citation's written parameters leaked into a nested citation of the same sort.** The
   check of a cited clause bound the sort's canonical parameter variable, which every clause
   of the sort shares, and only where nothing had bound it. So a nested citation of the sort
   was checked at the outer citation's type. Fixed: each citation's written types are bound
   in a layer of their own, which shadows the outer layers, and are read through the outer
   layer first (`subst_with_unopened`). No row shows it: what a rule body can write there is a
   closed type or the clause's own parameter, and the check's verdict ("left free" or not) is
   the same at either type.
   While fixing it: a written type that names the parameter itself (`Fwd[A = Option[T = A]]`),
   where the outer citation fixes nothing for `A`, bound `A` to a type that names `A`. The load
   overflowed its stack, in the code before the review too ([L] below). Such a parameter is
   left free now ([Y]), and the citation is refused as not determined.
2. **A whole-type test a rule took no read of was left to fail at run time.** Fixed: it is
   refused at load, for every clause (`UnheldGoal::Whole`). No program known reaches it: the
   pre-pass takes the read wherever each variable is one a citation fixes, and there it can
   place it. While fixing it: a CLOSED type, one `stamped_type_route` builds no dictionary at,
   reached this refusal too. It is not this refusal's, as before the step ([C]).
3. **A clause's frame was extended before its read could be abandoned.** Skipped: after 2, a
   clause whose read is not placed is refused at load, so the extra frame variable is in no KB
   that loads.
4. **The hand-on path ran for a clause with no sort parameter.** The guard is restored on that
   branch ([H]).
5. **A variable of the clause's own left open in an implicit read's route.** No change: the only
   such variable is a type parameter the rule's head introduces. A goal's bracket cannot name
   one yet ("unresolved name", `d29`, `d54`), and a citation that leaves one open is refused as
   left open (MEASURED, probe `f8`). `cited_param_values` is now read once.
6. **The whole-type route dropped what its search said.** Fixed: where neither the operation's
   `requires` nor the provisions answer, and either says why (two providers), that is the
   refusal, in place of the line to write. No probe reaches it: a second `SortDomain` at a
   sort with a whole-type test cannot be written.
7. **The depth bound blamed a recursion for any deep type.** Fixed: a goal that cites the
   clause's own relation at a bracket names the recursion; any other goal is told its type is
   deeper than 32 levels.

**Found while fixing, and fixed ([N]).** `Fwd.go` cited from an operation with no bracket, `go`
holding no column at `A`, was refused twice. Once for `A`, by the route of `go`'s implicit read.
And once for `Wrap`'s `T` in `go`'s goal, which stands at that `A` (met with `?x`'s type). The
second says nothing more, and is no longer said: a goal's parameter that walks to a parameter of
the cited sort the citation fixes nothing for, where the citation is refused for that
parameter, is not refused again.

Back-outs, MEASURED (one build, a switch per fix, removed after; the testset above with
`wi_dapcn` added, 275 tests):

| switch | what it backs out | fails |
|---|---|---|
| [N] | the second refusal said | s3b6p's refused-once row (two refusals) |
| [Y] | a written type that names its parameter bound to it | s3b6p's refused-once row: the test binary overflows its stack |
| [L] | the binding as before the review: no layer, bound only where unbound, not read through the outer layer | the same |
| [C] | a closed type refused as one the clause holds no `SortDomain` of | nothing: `anthill-core` whole, optimized, with [C] and [H] backed out, 12 458 passed, 0 failed |
| [H] | the hand-on branch run for a clause with no sort parameter | the same run |

[C] and [H] are kept with no row: no program of the suite reaches either. Each restores, for its
case, what the code did before this step.

## S3b.6b+ — the gate (2026-12-13)

On the tree with every temporary switch removed:

- `scripts/test.sh`: 13 553 passed, 0 failed, 26 ignored, 36 binaries.
- `scripts/families.sh`: all pass; no verdict line moved.
- `ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p anthill-core`: 12 458 passed,
  0 failed, 9 ignored; the recipe observed is TWO-STEP.

## S3b.6b+ — after the gate (2026-12-13)

**The refusal's wording.** The growing recursion's refusal said "an instance larger than its own"
and "cite the recursion at the clause's own instance". The user's vocabulary (2026-11-22) never
calls a substituted sort an instance. It now says "a larger type than its own" and "cite the
recursion at the clause's own parameters". Two s3b6p rows are renamed with it:
`a_goal_with_no_bracket_on_its_own_sort_stands_at_the_clauses_own_parameters` and
`a_recursion_at_a_larger_type_passes_the_larger_types_domain`. The text changes, and no verdict:
MEASURED on the testset of the back-outs (`wi_dapcn`, `wi_atvc1`, `wi_d5wfq`, `wi_v69ps`), 275
passed, 0 failed.

**Why `Marker`'s provider is built from `TypeValue` (asked by the user, 2026-12-13).** A
`SortDomain` provider is chosen by its type. Its members, `check` and `fill`, take a value, and
none returns the type. A value of `Marker[T = Int64]` need not hold an `Int64`: `named(s: "x")`,
whose sort requires `Marker[T = Int64]`. And one that holds an `Int64` can be a
`Marker[T = String]`: `count(n: 1)`. MEASURED: `SortDomain[T = Marker[T = Int64]].check` keeps
`named(s: "x")` alone, and `SortDomain[T = Marker[T = String]].check` keeps `count(n: 1)` alone.
So the test compares the type the value's sort declares with `T`, and the provider holds `T`
itself, `TypeValue[T = T]`. At a closed type it is built at load, `TypeValue` included; the
program writes none of it.

**A recursion at a larger type over a whole-type test: "Keep the refusal" (decided with the
user, 2026-12-13).** A rule takes no `TypeValue` implicitly. Scala 3.8.4, the version scaland
builds with, stops the same chain at the same link. MEASURED: `def goM[A](d: Int)(using
SortDomain[Marker[A]])` calling `goM[Option[A]]` does not compile, "I found:
`markerSD[Option[A]](optTV[A](/* missing */summon[TypeValue[A]]))` But no implicit values were
found that match type TypeValue[A]". It compiles with `using TypeValue[A]`. `Option`'s
`go[A](d: Int)(using SortDomain[A])` compiles as it stands.

**Found, for the next step: S3b.6b++, before 6c** (decided with the user, 2026-12-13, "Next step,
before 6c").

1. *A recursion at a larger type over `Marker[T = A]` is refused, even where the sort states
   `requires TypeValue[T = A]`.* `sort Fwd[A]` with `requires TypeValue[T = A]` and `rule
   goM(?t, ?d) :- ?d <=> Nat.succ(p: ?n), Fwd[A = Option[T = A]].goM(?t, ?n)` is refused, "a
   larger type than its own" (probe `spec/declared2`). By §5.3 it loads: "A declared
   requirement can answer it directly, or through a conditional `provides`". One turn down,
   the goal needs `SortDomain[T = Marker[T = Option[T = A]]]`: a `Marker`, whose parameter is
   `Option[T = A]`. Today its provider is `Marker`'s as 6b derived it, from `TypeValue[T =
   Option[T = A]]`, so from the sort's `TypeValue[T = A]`. Not a regression:
   the 6b build refuses it too, and its base case alone (`spec/declared3`); this step loads the
   base case, `d0` answers `"tag"`. The cause: `implicit_domain_need` takes a hidden column
   where `stamped_type_route` has no route, and no route searches from a held `TypeValue`
   through `Marker`'s provider. So the recursion's columns grow to `MAX_IMPLICIT_DOMAIN_DEPTH`.
   **Decided with the user (2026-12-13):** "Marker provider should require its dependencies",
   "we can provide SortDomain[Marker[A]] :- SortDomain[A]", "WE CAN CHAIN IMPLICITS WITHOUT
   TYPEVALUE"; and, asked whether the next step does exactly that with no `TypeValue`, "Yes".
   The next step derives `Marker provides SortDomain[T = Marker[T = A]] :- SortDomain[T = A]`,
   where 6b derived it from `TypeValue[T = A]`. Its test compares the `SortDomain` it is given
   with the one at the type the value's sort declares, built at load where the sort declares
   it: for `tag(n: 1)`, whose sort declares `Marker[T = Int64]`, `SortDomain[T = Int64]`'s.
   Same provider, same type. That holds where every provider requires the `SortDomain` of each
   of its parameters ("requires its dependencies"). A derived provider today requires only the
   parameters a field fills (`reflect.anthill`); that step checks it. `Function`'s provider,
   which 6b also derived from `TypeValue`, is that step's to raise with the user. Then one turn
   down, `SortDomain[T = Marker[T = Option[T = A]]]` is built from
   `SortDomain[T = Option[T = A]]`, so from the rule's `SortDomain[T = A]`, and `goM`'s
   recursion loads as `go`'s does. An operation that cites `goM` at `X` writes `requires
   SortDomain[T = X]`, where today it writes `TypeValue[T = X]` (probe `spec/tv`) or the whole
   `SortDomain[T = Marker[T = X]]`. Whether the refusal of a growing recursion, and the
   whole-type read, keep a case to refuse is that step's to measure. The search of a sort's
   `requires TypeValue[T = A]`, the fix first proposed for this, is not needed for it.
2. *A body goal `TypeValue[T = A]` at the sort's parameter never answers.* Older than this
   step: the 6b build answers the same (probe `spec/tvdecl`). `Fwd[A = Int64].tv(Nat.zero)`,
   whose clause is `tv(?d) :- TypeValue[T = A], ?d <=> Nat.zero`, answers nothing, and `rule
   bare(?d) :- Fwd.tv(?d)` loads. A silent failure: refuse it, or read it as a declaration. To
   decide in that step.

**The spec text of this step.** Changes 1 to 3 to §5.3 are applied, each "Apply as shown"
(2026-12-13): the long sentence on a rule's requirements split; the `SortDomain` a rule takes
with no line written; an equation takes none. The sentences on a recursion at a larger type are
left out: the next step changes that rule.

**Still open, to ask the user one at a time:**

- `d29`, `d54`: a rule's own type parameter cannot be written in a goal's bracket ("unresolved
  name").
- An untyped head column handed to a sibling goal with no bracket is refused as left open.
- A relation with one fact types its column, and a rule of a sort that reads that column at the
  sort's parameter takes the fact's type for the parameter, whatever the citation fixes. Over
  `fact opts("o", some(value: 1))`, `sort Fwd[A]` with `rule go(?t) :- opts(?t, ?x), Wrap[T =
  A].el(?x)`: both `Fwd[A = Int64].go(?t)` and `Fwd[A = String].go(?t)` answer `"o"` (probe
  `spec/one`). Older than this step: the 6b build answers the same.

## S3b.6b++ — measured (2026-12-13)

The step, as decided ("S3b.6b+ — after the gate", item 1): the kernel derives `Marker provides
SortDomain[T = Marker[T = A]] :- SortDomain[T = A]`, with no `TypeValue`. Its test compares the
`SortDomain` it is given with the one at the type the value's sort declares, built at load. That
holds where every provider requires the `SortDomain` of each of its parameters. MEASURED on
`ff221671e` (probes `target/s3b6/probes/pp/`, and `spec/` from S3b.6b+):

| probe | program | today |
|---|---|---|
| `spec/inplace` | `goM` over `Marker[T = A]`, its recursion at `Fwd[A = Option[T = A]]` | refused, "a larger type than its own"; without the recursion `Fwd[A = Int64].goM` answers `"tag"`, at `String` `"stag"` |
| `spec/tv` | `cntM[X]` citing `goM` at `X` | loads with `requires TypeValue[T = X]`; refused with `requires SortDomain[T = X]` |
| `pp/phantom` | `sort Ph[T]` with `entity ph`; `PI` requires `Marker[T = Ph[T = Int64]]`, `PS` `Marker[T = Ph[T = String]]`; `atInt(?x) :- m(?x), SortDomain[T = Marker[T = Ph[T = Int64]]].check(?x)` | `pi` alone |
| `pp/phantom` | `SortDomain[T = Ph[T = Term]]`; `SortDomain[T = Box[T = Term]]`, `Box` with `entity box(v: T)` | the first loads: `Ph`'s provider takes no condition at `T`; the second is refused |
| `pp/hs` | `HI` requires `Marker[T = HashSet[T = Int64]]`, `HSTR` `Marker[T = HashSet[T = String]]`; `atInt` at `Marker[T = HashSet[T = Int64]]` | `hi` alone |
| `pp/hs2`, `pp/map` | `SortDomain[T = HashSet[T = Int64]]`; `SortDomain[T = Map[K = Int64, V = Unit]]` | both refused, "no provider answers" |

The library, surveyed (`SortInfo` against `ProvidesConditionInfo`): 11 sorts with constructors
and type parameters, 7 with a parameter no condition covers. One of the 7 has a `SortDomain`:
`SortedSet[T, O]`, with a condition at `T` and none at `O`, its named requirement `requires O:
WeakOrd[T]`. Six have none: `HashSet` (its field is a `Map`, which has none), `Delay`,
`FilteredStream`, `MappedStream`, `MutableStack`, `StoredRef`.

What the decided design does to each, before anything else changes:

- `pp/phantom`'s `atInt` answers `pi` and `ps`: `Ph[T = Int64]` and `Ph[T = String]` share one
  provider. With a condition at every parameter it answers `pi` alone, and `SortDomain[T =
  Ph[T = Term]]` is refused, as `Box`'s is.
- `pp/hs`'s `atInt` is refused at load: there is no provider at `HashSet[T = Int64]` to build
  `Marker`'s from. A typed column at that type keeps its conformance guard, as one at
  `Marker[T = Term]` does today.
- `spec/tv`'s `cntM` loads with `requires SortDomain[T = X]`, and with `requires TypeValue[T =
  X]` alone it is refused.
- `spec/inplace` loads, and its recursion answers as `go`'s does.

**Why the six have no `SortDomain`, in the kernel's words** (user, 2026-12-13: "What are those
types? Why they have no SortDomain? … we lose it forever or on some stage SortDomain will be
built? On what?"). Printed by a throwaway program that reads `sort_domain_decline_reason` after
the product's load, deleted after the run:

| sort | what it is | its constructor | the recorded reason |
|---|---|---|---|
| `Delay[T, E]` | a suspended computation | `delayed(thunk: () -> T @ E)` | `thunk` names `T` inside a type whose domain tests the whole type; that test reads `T` as a type, which `Delay`'s own domain does not hold |
| `MappedStream[Source, SourceElement, T, …]` | a lazy `map` over a stream | `mapped(source: Source, fn: (SourceElement) -> T @ {TransformEffects})` | the same, at `SourceElement` |
| `FilteredStream[Source, T, …]` | a lazy `filter` over a stream | `filtered(source: Source, pred: (T) -> Bool @ {PredicateEffects})` | the same, at `T` |
| `HashSet[T]` | a set kept in a host map | `hashSet(m: Map[K = T, V = Unit])` | `m`'s type has no `SortDomain`. `Map`'s: "a sort with no constructors has no domain when its values are its own (an operation of its own returns or receives one), and no check of them is built yet (proposal 077 question 9)" |
| `MutableStack[T]` | a stack kept in a host cell | `internal mutableStack(rep: Cell[V = List[T]])` | `rep`'s type has no `SortDomain`; `Cell`'s reason is `Map`'s |
| `StoredRef[T]` (`anthill.reflect`) | a value with a handle to the fact that stores it | `stored_ref(value: T, reference: FactRef)` | `reference`'s type has no `SortDomain`. `FactRef` is an opaque sort (`sort FactRef = ?`); it never reaches the derivation, so no reason is recorded. `Term` is the same |

When each gets one, by the plan above:

- `Delay`, `MappedStream`, `FilteredStream`: in this step, if `Function`'s provider is chained as
  `Marker`'s is, `Function provides SortDomain[T = Function[A = A, B = B, E = E]] :- SortDomain[T
  = A], SortDomain[T = B], SortDomain[T = E]`. Their reason is 6b's `TypeValue` chain itself. Then
  `Delay`'s provider is derived as `Option`'s is, from `SortDomain[T = T]` and the one at `E`. The
  open part, `Function`'s question: `E` is an effect row, and no effect row has a `SortDomain`.
- `HashSet`, `MutableStack`: in 6c, which reads a value the host makes at its sort and at the types
  its contents show. `Map`'s provider is then built from `SortDomain[T = K]` and `SortDomain[T =
  V]`, `Cell`'s from `SortDomain[T = V]`, and `HashSet`'s and `MutableStack`'s are derived from them
  with no further change: a sort gets one when every field's type has one.
- `StoredRef`: in 6d, which gives an opaque sort a domain. `FactRef` has no parameter; `StoredRef`'s
  provider is then built from `SortDomain[T = T]`. `Term` gets one there too.

So a `Marker` over `HashSet` or `MutableStack` keeps its conformance guard alone from this step
until 6c, and one over `StoredRef` until 6d. No test, library file or example writes a `Marker`
over any of these types (grep).

**Found on the way, older than this step, not asked yet.** A rule-body goal that cites the domain of
a sort with none loads with no refusal, and answers nothing: `rule r(?x) :- Hs.domain(?x)` over
`sort Hs[T] entity hs(m: Map[K = T, V = Unit]) end` loads clean, and so does
`anthill.prelude.HashSet.domain(?x)`, whose query `r(?x)` gives "no solutions" (probes
`pp/why/nd`, `pp/why/domHashSet`). `relation.rs`'s `domain_value_face_refusal` says such a citation
is refused, naming the reason; the goal `Map.domain(?x)`, whose name was never minted, is refused,
"names nothing … can NEVER match".

**Decided with the user (2026-12-13), "Yes, until 6c/6d".** A `Marker` over a type with no
`SortDomain` keeps its conformance guard alone until the step that builds that type's `SortDomain`:
6c for `HashSet` and `MutableStack` (through `Map` and `Cell`), 6d for `StoredRef` (through
`FactRef`). This step does not build `Map`'s, `Cell`'s or an opaque sort's `SortDomain`.

**`Function`'s provider, measured (2026-12-13; probes `pp/fx/`).** 6b derived it `:- TypeValue` at
`A`, `B` and `E`. `TypeValue` is derived for every sort, a parametric one over all its parameters
(`reflect.anthill`, `TypeValue`'s note), so an effect has one: `Error[T = String]`'s from
`String`'s. A row has one where each of its effects has one (`row_type_value_instance`).
`SortDomain` is derived only where the kernel can also test and enumerate the values, and an
effect has no values: no effect and no row has one.

| program | today |
|---|---|
| `SortDomain[T = (Int64) -> Int64].check(?x)` | loads |
| `SortDomain[T = (Int64) -> Int64 @ {Error[T = String]}].check(?x)` | loads |
| `SortDomain[T = (Int64) -> Int64 @ {Error}].check(?x)` | refused: no `TypeValue` at `Error` with its payload open |
| `SortDomain[T = {}]`, `SortDomain[T = {Error}]`, `SortDomain[T = Error[T = String]]` | refused, no provider |
| `inc`, `boom` (`{Error}`), `boomS` (`{Error[T = String]}`), `boomI` (`{Error[T = Int64]}`), named in facts; a column at `(Int64) -> Int64 @ {Error[T = String]}` | `inc`, `boom`, `boomS`; `boomI` refused |
| the same at `@ {Error[T = Int64]}` | `inc`, `boom`, `boomI` |
| the same at `@ {Error}` (no provider: the guard alone) | all four |
| a column at `(Int64) -> Int64 @ {ConsoleOutput}` | refused at load, "a rule body performs no effect"; the same on 6b, a rule of its own |

The function test is not "the same type": `inc`, which raises nothing, passes where `{Error[T =
String]}` is allowed. So the provider tells the test which type the column is at, and the test
checks that the function's own type fits it, as today.

**What a `SortDomain` is for an interface object, from the proposals** (user, 2026-12-13: "I think
we still have no understanding, what should be in SortDomain for things, which are interface
objects, like Set and Function"; "can you sumarize - what we want to do in this case? (and is it
described in some proposals?)").

- Every type has one (user, 2026-09-25; `reflect.anthill`, `SortDomain`'s note).
- Proposal 077, open question 9, DECIDED (user, 2026-11-27): a type with no constructors gets a
  provision; its `check` is the outer-type test and its `fill` waits. A function type gets one
  provision per shape, as a tuple does, its members the outer-type test.
- REFINED (user, 2026-12-05), a spec its providers implement (`Set`): `check` is deep. It is
  dispatched on the value, as `Set.contains(s, x)` is: the value's own sort checks it with its own
  domain, at `HashSet[T = X]`, built from the passed `SortDomain[T = X]`, so the elements are
  checked too. `fill` waits. Step 6c builds it.
- 060.1 §9 item 5: a value is checked against the type its citation fixed, and never asked its
  type to decide one. Proposal 073: a value of an abstract type is an instance of its sort, its
  dictionary deduced at load and kept in the requirement channel.

MEASURED today (probe `pp/set/st`): `Set` has no `SortDomain`, and a column `?x: Set[T = Int64]`
answers nothing for a set of `Int64` and for a set of `String` (`atInts(?t)`: no solutions).

What no proposal decides. At `Set`, `SortDomain[T = X]` has a job: it checks each element. At a
function type the check reads the function's type alone, so the providers at `A`, `B` and `E` have
no job but to tell the types apart. 6b did that with `TypeValue`. With `SortDomain` in its place,
an effect needs a provider too, though it has no values. No proposal says what a function type's
provider is built from, or what an effect's domain is.

**Asked by the user (2026-12-13): "So, function will have the same provider - which check asks and
fill wait ?"** Yes: one provider, `Function`'s, for every function type, as `Option`'s serves every
`Option[T = …]`. Its `check` asks whether the function's own type fits the column's, and waits on an
unbound value; its `fill` waits and makes no function. That is what 6a and 6b built; this step
changes only what the provider is built from, the providers at `A`, `B` and `E` in place of
`TypeValue`. They are what tell `check` the type when it comes through a sort's parameter
(`Delay`'s `thunk: () -> T @ E`). So `E` needs one: an effect is a sort with no constructors too,
and the same kind of provider fits it, its `check` holding for no value. Today the rule gives it
none, because an effect declares operations (`raise`, `reify`), as `Function` declares `apply` and
was let in by name in 6b.

**Asked by the user (2026-12-13): "How is possible to check instance of function ?"** By the type the
typer gave it, which the value keeps (step 6a, `value_type.rs`): an operation's reference is at its
signature, a closure at the type stamped on its lambda, effects included. The test asks whether
that type fits the column's with the typer's own comparison (`types_compatible`), and waits where
the value's type is not one fixed type (a generic operation's reference, a closure made in a
generic operation, a value the host makes). It does not run the function: what the function
returns is the typer's guarantee, checked when its body was typed. Measured on the current build:
`pp/fx/fx` and `pp/fx/fx2`.

**Asked by the user (2026-12-13): "what meanse 'effect get the same provider'. ? provider of
SortDomain[Function[E]]. or provider of Effect class ?"** Neither: a provider of `SortDomain` at the
effect's own type. `Function`'s provider changes from `:- TypeValue[T = A], TypeValue[T = B],
TypeValue[T = E]` to `:- SortDomain[T = A], SortDomain[T = B], SortDomain[T = E]`, so at `(Int64) ->
Int64 @ {Error[T = String]}` it needs `SortDomain[T = {Error[T = String]}]`, the row's, built from
`SortDomain[T = Error[T = String]]`, the effect's; neither exists. The question is whether the kernel
derives `Error provides SortDomain[T = Error[T = T]] :- SortDomain[T = T]`, as `Marker`'s, and one at
each row. `Error provides Effect[T = Error[?]]`, the effect's registration, is not touched.

**Asked by the user (2026-12-13): "How SortDomain[E] used for check ?"** It is read, not run. The
run-time test rebuilds the column's type from the provider it is given
(`whole_type_test_dictionary_type`, `fact_goals.rs`): `Function`'s provider at its sort, each
parameter at the type its sub-provider says it is at; a row's sub-provider holds one per effect, read
back as the row (`type_of_type_value_dictionary`). The test then asks whether the function's own type
fits that type. The effect's and the row's own `check` and `fill` are never called; they exist
because every `SortDomain` provider has them. The same holds for `Marker`'s provider at `A` in the
decided design.

**Decided with the user (2026-12-13), "Yes, derive them".** The kernel derives a `SortDomain`
provider at each effect, built from its parameters' (`Error provides SortDomain[T = Error[T = T]]
:- SortDomain[T = T]`; `ConsoleOutput provides SortDomain[T = ConsoleOutput]`), let in by being an
effect though it declares operations, as `Function` is let in by name; and one at each closed
effect row, built from its effects' (`{}`'s from nothing). `Function`'s provider is built from
`SortDomain` at `A`, `B` and `E`. An effect's `check` holds for no value and its `fill` waits; the
function test reads them, and never runs them. A row whose effect leaves its payload open (`{Error}`)
has none, as it has no `TypeValue` today: a column there keeps its guard alone, as today.

**Asked by the user (2026-12-13): "But if it is never called, why we need in ?"** For what it carries,
not for its members. A sort's derived check is one clause for every value of its parameters: `Delay`'s
check of `thunk` is one clause whether `E` is `{}` or `{Error[T = String]}`. The citation fixes `E`
at load; the clause runs at run time and must learn it there. The provider is how the citation hands
it over: `Delay`'s, built at load from `SortDomain[T = Int64]` and `SortDomain[T = {Error[T =
String]}]`, and the check reads `E` off the second. `Marker`'s provider at `A` is used the same way
in the decided design. Without a provider at an effect, nothing carries the row to run time: a
function type whose row names an effect has no provider, and its column keeps the guard alone
(`boomI` passes at `@ {Error[T = String]}`, where it is refused today).

Paused, not reported yet: a probe of `SortedSet`'s ordering parameter `O` under a `Marker`
(`pp/so/so`); its first form is refused at load at `SortedSet[T = String]` written with no `O`.

**Confirmed with the user (2026-12-13), "Keep it"**, after the question above: the kernel derives
the `SortDomain` providers at effects and effect rows.

**`SortedSet`'s ordering parameter, measured (2026-12-13; probes `pp/so/`).** `SortedSet[T, O]` writes
`requires O: WeakOrd[T]`, a named requirement, so `O` is a parameter of the type whose value is a
provider of `WeakOrd[T]` (`String`'s own, or a program's `ByLength`). It is the library's only such
parameter. Its derived `SortDomain` takes a condition at `T` and none at `O`.

| program | today |
|---|---|
| `BL` requires `Marker[T = SortedSet[T = String, O = ByLength]]`, `DF` `Marker[T = SortedSet[T = String, O = String]]`; `atBL(?x) :- m(?x), SortDomain[T = Marker[T = SortedSet[T = String, O = ByLength]]].check(?x)`, `atDF` at `O = String` | `atBL`: `bl` alone; `atDF`: `df` alone (`TypeValue` reads `O`) |
| `SortDomain[T = SortedSet[T = String, O = ByLength]].check(?x)` | loads |
| `SortDomain[T = ByLength].check(?x)` | refused, no provider: `ByLength` has no values |

So "a condition at every parameter" cannot be `SortDomain` at `O`: it would take `SortedSet`'s provider
away at `O = ByLength`. With nothing at `O`, the two types share one provider and a `Marker` over them
cannot tell them apart. What `O` depends on is the provider it names, which `SortedSet` already
requires.

**Decided with the user (2026-12-13), "Hold O's provider".** At `O`, `SortedSet`'s `SortDomain`
provider holds the `WeakOrd[T]` provider that `O` names: `ByLength`'s, or `String`'s own.
`SortedSet` already requires it (`requires O: WeakOrd[T]`). So the provider is built from
`SortDomain[T = T]` and the provider at `O`, with no `TypeValue`. A parameter a named requirement
introduces is held this way in every sort, not in `SortedSet`'s alone. The test reads the type at
`O` off that provider. A `Marker` over the two types tells them apart, as today: `atBL` answers
`bl` alone and `atDF` `df` alone. `SortDomain[T = ByLength]` is not needed and is not built.

**A spec goal at a sort's parameter, measured (2026-12-13; probes `pp/tvg/`).** This is item 2 of
"S3b.6b+ — after the gate": a body goal `TypeValue[T = A]` that never answers. It is not
`TypeValue`'s alone. Every spec goal at the sort's own parameter fails, whatever the spec:

```anthill
namespace g
  import anthill.prelude.{Int64, WeakOrd}
  import anthill.reflect.{SortDomain, TypeValue}
  rule own[B](?x: B, ?d) :- WeakOrd[T = B], ?d <=> 1
  sort States[T]
    requires WeakOrd[T = T]
    rule has(?d) :- WeakOrd[T = T], ?d <=> 1
  end
  sort Silent[T]
    rule has(?d) :- WeakOrd[T = T], ?d <=> 1
    rule tv(?d) :- TypeValue[T = T], ?d <=> 1
    rule dom(?d) :- SortDomain[T = T], ?d <=> 1
  end
end
```

| query | today |
|---|---|
| `own(5, ?d)` | `?d = 1`: the guard at the rule's own type parameter is its declaration |
| `States[T = Int64].has(?d)` | no solutions, though the sort states `requires WeakOrd[T = T]` |
| `Silent[T = Int64].has(?d)`, `.tv(?d)` | no solutions; the program loads clean |
| `Silent[T = Int64].dom(?d)` | no solutions, though a rule takes `SortDomain` with no line written |
| `require WeakOrd[T = T]` in place of the guard (`askreq`) | refused at load: "states a requirement of a type parameter the rule's head introduces, and this one names none" |
| in `sort B1[T]` with `requires PartialEq[T = T]`: `same(?x: T, ?y: T) :- PartialEq[T = T], ?x = ?y` and `same2` without the guard (`k1`) | `B1[T = Int64].same(1, 1)` has no solutions; `same2(1, 1)` holds |
| an operation of `sort B0[T]` with `requires PartialEq[T = T]` of its own (`o0`) | loads; `B0[T = Int64].same(1, 1)` is `true` |

What §5.3 says. "A sort's type application written as a goal … holds where type checking finds the
instance." "A rule of a sort holds the requirements its sort states." "A rule declares a requirement
as an operation does: a type parameter on the head's introducer and a guard naming the spec at it."
So at `States[T = Int64]` the guard holds, and at `Silent[T = Int64]` the `SortDomain` guard holds.
Both are bugs against the text. Where the sort states nothing (`Silent.has`, `Silent.tv`), the
search finds nothing at load, and §5.3 says the clause is then refused. The explicit `require` there
is refused already. The other reading would let the guard declare the rule's own requirement at the
sort's parameter, as an operation's `requires` does; that changes §5.3.

**Decided with the user (2026-12-13), "Refuse it".** A spec goal at a sort's own parameter, in a
rule of the sort, follows §5.3 as written:

- Where the sort states the requirement, the goal holds by it: `States[T = Int64].has(?d)` gives 1.
- `SortDomain[T = T]` holds by the domain the rule takes with no line written:
  `Silent[T = Int64].dom(?d)` gives 1.
- Where the sort states nothing, the clause is refused at load, as `require WeakOrd[T = T]` there
  is today. The error names the two ways to write it: `requires WeakOrd[T = T]` on the sort, or a
  type parameter of the rule's own (`rule has[B](?x: B, ?d) :- WeakOrd[T = B], …`).
  `Silent.has` and `Silent.tv` are refused.

§5.3 is not changed. This step fixes the three.

**A `.domain` goal of a sort with no domain: fixed in this step.** Re-measured on `ff221671e`:
`Hs.domain(?x)`, `HashSet.domain(?x)`, `Delay.domain(?x)`, `MutableStack.domain(?x)` and
`StoredRef.domain(?x)`, written as rule-body goals, load clean and answer nothing. The kernel
mints `<Sort>.domain` even where no clause follows, so that a citation can say why
(`exit_scope`'s note, `load.rs`). `domain_value_face_refusal` (`relation.rs`) gives that reason,
but only where `.domain` is cited as a relation value (`relation_columns_and_params`). A body goal
never reaches it. The fix raises the same refusal at a body goal and a query goal. It is small,
so it goes in this step, with no ticket (CLAUDE.md: fix inline).

**Two kinds of parameter that are not a type, measured (2026-12-13; probes `pp/kinds/`).** "A
provider holds its parameters' providers" needs a provider at each parameter. Two kinds of
parameter have none today.

*A parameter that takes a type constructor* (`sort HK[F[T]]`, §5.2 "A higher-kinded parameter
takes a constructor"). `Option` at `F` is not a type, so there is no `SortDomain[T = Option]`.

```anthill
namespace hk
  import anthill.prelude.{Int64, List, Option}
  import anthill.reflect.SortDomain
  sort HK[F[T]]
  end
  sort OptTag
    entity otag(n: Int64)
    requires HK[F = Option]
  end
  sort ListTag
    entity ltag(n: Int64)
    requires HK[F = List]
  end
  sort Tag[F[T]]
    entity tag(n: Int64)
  end
  fact hs(otag(n: 1))
  fact hs(ltag(n: 2))
  rule chkO(?x) :- hs(?x), SortDomain[T = HK[F = Option]].check(?x)
  rule tagL(?x) :- ?x <=> tag(n: 1), SortDomain[T = Tag[F = List]].check(?x)
end
```

| query | today |
|---|---|
| `chkO(?x)` | `otag(n: 1)` alone: 6b reads `F` through `TypeValue` (the 6b row `a_marker_over_a_higher_kinded_parameter_tests_it_too`) |
| `tagL(?x)` | `tag(n: 1)`: `Tag`'s provider holds nothing at `F` |
| `atList` / `atOpt`, a `Marker` over `Tag[F = List]` / `Tag[F = Option]` (`hk`) | `tl` alone / `to` alone, through `TypeValue` |

No library sort with values has a constructor parameter. Tests declare about 30 such sorts. Most
are specs with operations, which take no whole-type test.

*A parameter bound to a value* (`Vec[T = Int64, N = 3]`). It is declared as any parameter
(`sort N = ?`), and is a value by use.

| program (`vp`, `vp1`) | today |
|---|---|
| `sort Vec[T, N]` with `entity vec(items: List[T = T])`; `SortDomain[T = Vec[T = Int64, N = 3]].check(vec(items: [1]))`; a column `?x: Vec[T = Int64, N = 3]` | both hold: `Vec`'s provider holds nothing at `N` |
| a `Marker` over `Vec[T = Int64, N = 3]` and `N = 4` | refused at load: "no provider answers `TypeValue[T = 3]`" |

If `Vec`'s provider requires `SortDomain` at `N`, then at `N = 3` it needs `SortDomain[T = 3]`,
which nothing provides. So `Vec[T = Int64, N = 3]` would lose the provider it has today.

**Decided with the user (2026-12-13), "Hold F's provider".** At a parameter that takes a type
constructor, the provider holds the constructor's own `SortDomain` provider, not applied to any
element. At `F = Option` it holds `Option`'s. A constructor written with some of its parameters
(`F = Pair[A = Int64]`) is held with the providers at those: `Pair`'s, with `Int64`'s at `A`. The
test reads the constructor off it. So `chkO` answers `otag(n: 1)` alone and `tagL` holds, as
today, with no `TypeValue`. A constructor whose types have no `SortDomain` (`Map`, until 6c)
gives no provider; a type built with it keeps its guard alone. 6d's columns at `F[T = A]` apply
this provider to the one at `A`. This step builds it, and does not apply it.

**Decided with the user (2026-12-13), "One-value provider".** A value written in a type's bracket
has a `SortDomain` provider of its own, whose only value is that value. Its `check` holds for
that value alone, and its `fill` gives it. It is kernel-built, as the effect providers are. At a
parameter bound to a value, a provider holds it: `Vec`'s holds `3`'s at `N = 3`. The test reads
the value off it. So `dom` holds, as today, and `at3` loads and gives `v3` alone, where it is
refused today.

So a derived provider holds, at each parameter: `SortDomain` at a type; at an effect row, the
row's; at a named requirement's parameter, the provider it names (`O`); at a constructor
parameter, the constructor's provider (`F`); at a value, the value's one-value provider.

**Asked by the user (2026-12-13): "Here - looks like any value can be own SortDomain. <=> (or Eq
?). for check, value for fill."** Yes: a value written in a type's bracket is its own domain, and
its `fill` gives the value. For `check`, measured on `ff221671e` (probes `pp/onev/`):

- A type's bracket holds a literal: an `Int64`, a `Float`, a `String`, a `Bool`, or a const's
  value (`Float.nan`, read as `nan`). An entity value there is a syntax error (`pt`).
- Types are told apart by the literal itself. `Vec[T = Int64, N = 3]` where `Vec[T = Int64, N =
  4]` is expected is refused, "expected …, got …" (`ok`); so is `"b"` where `"a"` is (`fl3`).
  `-0.0` is read as `0.0` (`fl`, `fl2`).
- A type at `nan` is the same type as itself: `Vec[T = Int64, N = Float.nan]` passes where the
  same type is expected (`nan2`).

So the check compares by structure, `===`: what `<=>` does with a bound value. Like every check,
it waits on an unbound one and binds nothing; `fill` binds. Not by `Eq`: `Eq` is a dispatched
member, and at `nan` it says `nan = nan` is false, so the domain of `Vec[T = Int64, N =
Float.nan]` would refuse the type's own value.

**Decided with the user (2026-12-13), "By structure".** The one-value provider's `check` compares
by structure, `===`. It waits on an unbound value and binds nothing. Its `fill` binds the value
(`?x <=> 3`).

**The older findings of "S3b.6b+ — after the gate", re-measured (2026-12-13; probes `pp/older/`).**

*A rule's own type parameter in a goal's bracket* (`d29`, `d54`). §5.3 says the parameter "is rigid
in the rule's body, as a sort's parameter is in a member".

```anthill
namespace own
  import anthill.prelude.{Int64, String}
  fact vals("i", 1)
  fact vals("s", "a")
  sort Wrap[T]
    rule el(?x: T) :- true
  end
  rule goB[B](?b: B, ?t) :- vals(?t, ?x), Wrap[T = B].el(?x)
  rule atInt(?t) :- goB[B = Int64](5, ?t)
end
```

Refused at load: "unresolved name 'B' in scope 'own'". It should load, and `atInt` give `"i"`.

*A relation with one fact fixes a sort's parameter.*

```anthill
namespace one
  import anthill.prelude.{Int64, String, Option}
  import anthill.prelude.Option.{some}
  fact opts("o", some(value: 1))
  fact vals("v", 1)
  fact vals("s", "a")
  sort Wrap[T]
    rule el(?x: T) :- true
  end
  sort Fwd[A]
    rule go(?t) :- opts(?t, ?x), Wrap[T = A].el(?x)
    rule go2(?t) :- vals(?t, ?x), Wrap[T = A].el(?x)
  end
  rule atInt(?t) :- Fwd[A = Int64].go(?t)
  rule atStr(?t) :- Fwd[A = String].go(?t)
  rule atOpt(?t) :- Fwd[A = Option[T = Int64]].go(?t)
  rule twoInt(?t) :- Fwd[A = Int64].go2(?t)
  rule twoStr(?t) :- Fwd[A = String].go2(?t)
end
```

| query | today | right |
|---|---|---|
| `atInt(?t)`, `atStr(?t)` | `"o"` each | no solutions: `some(value: 1)` is neither an `Int64` nor a `String` |
| `atOpt(?t)` | `"o"` | `"o"` |
| `twoInt(?t)`, `twoStr(?t)` | `"v"`, `"s"` | the same |

With one fact, the typing of `go` takes the fact's type, `Option[T = Int64]`, for `A`, and every
citation answers by it. With two facts, the column's type is wider, and each citation's `A` is
checked at run time.

*An untyped head column handed to a sibling goal with no bracket* is refused as left open. That
is the S3.5d decision (row (g), `againOr`), kept by S3b.6b+. It stays, and is not asked again.

**Decided with the user (2026-12-13), "Own step, before 6c".** The two older bugs above (a rule's
own type parameter in a goal's bracket; a relation with one fact fixing a sort's parameter) are
fixed in a small step of their own, right after this one and before 6c. This step does not touch
them.

## S3b.6b++ — the plan (2026-12-13)

Every question above is decided. What this step builds:

1. `Marker`'s provider and `Function`'s are built from `SortDomain` at their parameters, in place
   of `TypeValue` (`sort_domain_derive.rs`, the `TypeTest` kind).
2. Every derived `SortDomain` provider holds a provider at each parameter, phantom ones included:
   `SortDomain` at a type; the row's at an effect row; the provider it names at a named
   requirement's parameter (`O`); the constructor's own provider, unapplied, at a constructor
   parameter (`F`); the one-value provider at a value (`N = 3`).
3. Kernel-built providers: one at each effect, from its parameters' (`Error`'s from `T`'s); one at
   each closed effect row, from its effects' (`{}`'s from nothing); one at each value written in a
   type's bracket (its `check` is `===`, its `fill` binds the value). An effect's and a row's
   `check` holds for no value and their `fill` waits; the test reads them and never runs them.
4. The run-time whole-type test reads the column's type off the `SortDomain` provider it is given,
   each parameter off the provider held there, in place of `type_of_type_value_dictionary`.
5. A function field over a sort's parameters is fillable, so `Delay`, `MappedStream` and
   `FilteredStream` get a `SortDomain`.
6. A spec goal at a sort's own parameter holds by the requirement the sort states; `SortDomain`
   there holds by the domain the rule takes with no line written; where the sort states nothing,
   the clause is refused at load.
7. A `.domain` goal of a sort with no domain is refused at load, in a rule body and in a query,
   with `domain_value_face_refusal`'s reason.

Measured after the build: whether the refusal of a recursion at a growing type
(`UnheldGoal::Grows`) and the whole-type read still have a case to refuse.

## S3b.6b++ — built (2026-12-13)

**RESUME HERE** if the session stops: plan items 1–7 are built, uncommitted, with their test rows
(`wi_v69ps_s3b6pp_provider_chains_test`, 10) and the back-outs below; the review, the gate and the
spec text are not done. Probes are under
`rustland/target/s3b6/probes/pp/` (gitignored); `../bin/cmp_probes.py <files>` runs every rule of a
probe under the current CLI and the 6b one (`target/s3b6/head6b-target/debug/anthill`) and marks
the answers that differ.

What each plan item became, where it differs from the plan's words:

1. `Marker`'s and `Function`'s providers are `:- SortDomain[T = …]` at each parameter
   (`sort_domain_derive.rs`).
2. Every parameter is a condition but a named requirement's (`fill_derive::condition_params`).
   Two cases the plan did not name, found by the probes:
   - An effect row that is one row variable (`@ E` over a sort's parameter `E`) is that variable
     (`EffectRow::Tail`). Without it `Delay`'s `thunk: () -> T @ E` stayed unfillable, and
     `SortDomain[T = Delay[T = Int64, E = {}]]` was refused, "no provider answers", as at 6b.
   - A sort with constructors holds a provider at a constructor parameter too (`F` of `sort
     Tag[F[T]]`). The loader listed only its plain parameters for its domain. MEASURED before the
     fix: `Marker[T = Tag[F = List]]` was read as `Marker[T = Tag]`, so a column at it passed a
     value at `Marker[T = Tag[F = Option]]` (probe `pp/kinds/hk`, `atList` gave `tl` and `to`; 6b
     gave `tl` alone). The table that fills a bare name's unwritten parameters keeps the plain ones
     (`DomainJob::recorded_params`), so a bare `Tag` in a field or a typed column reads as before.
3. The kernel-built providers: an effect's (`SortDomainKind::Effect`), a closed row's (under the
   row's head), a value's (`KnowledgeBase::one_value_provider`). A value's provider is found by the
   resolver (`synth::one_value_instance`) beneath a type's provider; a program cannot write
   `SortDomain[T = 3]` itself (refused, "not decided by the goal's types"), so its `check` and
   `fill` are read, never run, as an effect's and a row's are.
4. The run-time reader is `resolve::provider_type`.
5. As item 2's first case.
6. `rule_goal_routes::lower_own_parameter_spec_goals`. A spec goal at the sort's own parameter
   becomes a read of the requirement the sort states, and the goal `true`; `SortDomain` there
   becomes `__has_domain(?d)` over the domain the rule takes with no line written. A
   `__has_domain` at a type whose provider is built one level deep asks each part
   (`typing::type_has_sort_domain`).
7. In `rule_dispatch::subgoal_shape_error`, the check every goal at a committed position gets: a
   goal on a sort's `.domain` that no clause holds is refused with `domain_value_face_refusal`'s
   reason. In a bare `or` branch it is not refused, as a goal that names nothing is not.

A case the build got wrong, found by the probes after it (`pp/fx/fx`, `fx2`): a row whose effect
leaves its payload open, `{Error}`, got a provider, its payload `Unwritten`, where the decision says
it has none ("Yes, derive them"). A column at `(Int64) -> Int64 @ {Error}` then took a
dictionary, where at 6b it kept its guard alone. Fixed: such an effect makes its row's provider
fail to build (`typing::effect_leaves_a_parameter_open`, asked by each builder of a row's
provider), so the column keeps its guard alone, as at 6b, and `SortDomain[T = EH]` over a sort
whose field is at that type is refused, "no provider answers".

## S3b.6b++ — back-outs (MEASURED 2026-12-13)

One build, one switch per part (`S3B6PP_BO`), removed after; the switches are
`docs/measurements/077-s3b/s3b6pp-backouts.py`, run by `s3b6pp-backouts.sh`. The testset: this
ticket's rows, `wi_v69ps` (100, all passing with no switch).

| switch | what it backs out | fails |
|---|---|---|
| [C] | conditions only at the parameters some field fills | 6b++'s parameter no field fills, constructor parameter, value in a bracket |
| [K] | a constructor parameter left out of a sort with constructors | 6b++'s constructor parameter |
| [O] | a named requirement's parameter (`O`) a condition too | 6b++'s named requirement's parameter |
| [1] | no one-value provider | 6b++'s value in a bracket |
| [E] | no effect provider | 6b++'s effect row; 6b's `a_calls_requirement_of_the_domain_is_supplied`, `a_field_at_a_marker_or_a_function_type_is_checked_at_the_whole_type`, `the_written_test_runs_at_a_marker_and_at_a_function_type` |
| [R] | a row that is one row variable read as open | 6b++'s function field over a sort's parameters (`Delay`) |
| [X] | an effect with its payload open gets a provider | 6b++'s effect row |
| [G] | a spec goal at a sort's own parameter not lowered | 6b++'s two spec-goal rows |
| [H] | `__has_domain` holds whatever the evidence | 6b++'s spec goal held by the sort's requirement (`SortDomain` at a type with no domain) |
| [D] | a `.domain` goal of a sort with no domain not refused | 6b++'s `.domain` row: the rule body, the `not` and the query each (the query answers nothing, silently); its bare `or` branch passes by design |
| [P] | the whole-type test reads the provider's sort alone | 17: every 6b++ row that reads a type off a provider, 6a's three closure and reference rows, 6b's six marker and function rows, 6b+'s two |
| [W] | a read at `Marker[T = A]` taken whole | 6b++'s recursion at a larger type over a marker (refused, it grows) |

Every other row of `wi_v69ps` passes every switch: the earlier steps' rows reach none of these
parts, but for [P] and [E], which the table names.

## S3b.6b++ — the wider run and the review (2026-12-13)

`ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core`, the switches out: 10 782 passed, 6 failed
in `wi_tests`, every other binary green. `/code-review high` over the uncommitted tree found the
causes, with four smaller faults. Fixed:

- A header parameter written again in the body (`sort Box[T]` beside `sort T = ? @[…]`) entered
  the domain job twice; with every parameter a condition, the derived `fill` read one sub more
  than the typer lays out, and the load was refused (`wi_dv7dp`). One entry per key now.
- A named requirement's slot at a type still open (`Pair2[T = ?v, U = ?v, O = Down]`) was
  resolved, failed, and took the whole provider with it; the column's check faulted at the open
  type (`wi_cbrd2`'s query). At an open goal the slot holds the named provider unresolved, which
  is all the type read needs; a concrete goal is resolved and refused as before.
- The unwritten mark (`x: Box`, its `E` unwritten) was read as a type with no variable, so a
  bound value's check waited for ever (`wi_rydnv`'s `q`, `wi_s4d63`'s query). It is a fresh type,
  and a bound value holds there at some type (S3.5e, "Any type there").
- Moved by the decision, rewritten: `wi_shed7`'s `conditions_are_per_field` (060 §2.3) is now
  `every_parameter_is_a_condition`: `Tagged[T = Colour, O = Opaque]` has no domain, since
  `Opaque` has none, and its column flounders; at `O = Int64` it enumerates. `wi_hwd8a`'s refusal
  names `SortDomain[T = Term]` beneath the arrow, where it named `TypeValue[T = Term]`.
- Smaller: a refusal's text carried runs of spaces; two silent fallbacks (a relation named `r`
  in a repair, a node-carried binder read through the whole type) are now loud; the one-value
  `check` waits on a partly bound value, where it refuted it (no program reaches that `check`:
  a value's provider is read, never run).

After the fixes: `wi_shed7`, `wi_cbrd2`, `wi_dv7dp`, `wi_hwd8a`, `wi_rydnv`, `wi_s4d63` and
`wi_v69ps`, 402, all pass. The probes again, against the 6b build: a column at `(Int64) -> Int64 @
{Error}` answers as at 6b, its guard alone (`fx/fx`'s `raising`, `fx2`'s `anyErr`); `rig/cb`'s
`viaV` gives 1 and `rig/ry`'s `q` gives 7, as at 6b; the other function-type probes differ only in
how an unbound check's provider prints. Every difference of the earlier batches is one the plan
names: `.domain` of a sort with no domain refused with the reason (`why/`), `Delay` and the stream
sorts with a domain, the spec goals at a sort's own parameter (`tvg/`, `tvg2/`), and
`hs.anthill`'s `atInt`, refused until 6c/6d.

Left:

- **Open, to ask the user:** a whole-type test over a type whose WRITTEN `SortDomain` block takes
  no condition at a parameter. Its provider holds nothing there, so the type read off it is
  incomplete, and the test faults at run time (probe `pp/rig/wd`: `Box[T]` with `provides
  SortDomain[T = Box[T = T]] where rule fill(?x) :- ?x <=> box end`, a marker at `Box[T =
  Int64]`: "apply_check: the provider holds no provider at `wd.Box`'s parameter `T`"; 6b
  answered `"t"`). MEASURED again (2026-12-14, probes `target/s3b6/probes/explain/ex3`, `ex6`,
  `ex7`): a typed column at `Marker[T = WBox[T = Int64]]` and the rule of a sort cited at
  `Fwd[A = WBox[T = Int64]]` fault the same way, every answer conditional; with the block's
  condition written (`provides SortDomain[T = WBox[T = T]] :- SortDomain[T = T] where …`) the
  check answers `"wi"` alone. A derived inner domain (`DBox`, `List`) answers exactly, as at 6b.
  The user asked (2026-12-14) whether two types with one value set should be allowed. MEASURED
  (probes `target/s3b6/probes/explain/pos/`): the typer at load keeps them apart (`ids1`: an
  `Id[Order]` passed for an `Id[User]`, "expected Id[Of = User], got Id[Of = Order]"); a value
  check cannot (`ids2`: `id(1)` passes both); a marker over them can (`um` alone at
  `Marker[Id[User]]`, `om` alone at `Marker[Id[Order]]`). With the block's condition written,
  every whole-type test over `WBox` answers as at 6b (`whyc`, `px3c`, `px7c`: the column and the
  generic citation `"wi"` alone, `passW` nothing); `WBox`'s own `fill` and `check` answer `wbox`
  at `Int64` and `String` with or without it (`own`, `own0`); and `WBox` has no domain at a `T`
  with none (`cost1` against `cost3`: at `WBox[HashSet[Int64]]` the check is refused at load and
  the typed column only waits). A third answer, put to the user: the kernel adds the condition to
  every written block, at each parameter its head leaves open, as it does for a derived provider.
  On the VALUE side the test reads what the value determines (probe `explain/pos/vt`, 2026-12-14):
  its sort from its constructor, a parameter from a field at it (`gtag(1)` is a `GTag[Int64]`,
  held at `Marker[Int64]`; `gtag("s")` refused), and a parameter no field holds as any type —
  `ptag` of `sort PTag[A] requires Marker[A]` is a `PTag` at every `A`, and holds at
  `Marker[Int64]`, a definite answer.
- **Decided with the user (2026-12-14): a marker's `SortDomain` check stays the base case** — it
  reads the value's sort off its constructor and compares the sort's `requires` line with the type
  its provider names — and is not the union of the domains of the sorts that require it: "We don't
  know all instances of T". Any load can add a sort that requires the marker; only the value's own
  sort is always at hand. Asked after the user's "Why we have two things for one questions ?!!": the
  older conformance guard (proposal 060 §2) is still a typed column's test at a type with no domain
  and at an unbound argument (step 4's "S"), and is `SortDomain`'s base case where nothing is
  walked — a literal, a function value, a marker's value.
- **Decided with the user (2026-12-14): the kernel's type test is removed** ("We should remove
  it"), as step 6f, after 6e (the step list above). Asked after "We still have domain in
  proposal 060 ?!!" and "It will be eliminated or not ?".
- **Found 2026-12-14, asked with the user's "Can we write honest signatures ?": a written `fill`
  is not typed.** `fill` and `check` are declared untyped (`reflect.anthill`: "typed, it would be
  a typed head whose generated goal runs `fill` itself"; the user, the same day: "using typed
  rules will give us dependency of mechanism from themself"). So a block's written `fill` may bind
  `?x` to a value of another type. Over `sort Hue` (`hr`, `hg`) with `provides SortDomain[Hue]
  where rule fill(?x) :- ?x <=> "junk" end`, the file loads clean, `SortDomain[Hue].fill(?t)`
  answers `"junk"`, `rule anyHue(?h: Hue) :- true` answers nothing, and
  `SortDomain[Hue].check(hr)` fails, the block's `check` being derived from its `fill`. At a
  call the typer reads `check`'s argument at `T`: the query `chk("junk")`, over `rule chk(?t)
  :- SortDomain[Hue].check(?t)`, is refused, "expected Hue, got String". Declaring `fill(?x: T)`
  was put to the user and withdrawn: "we transform typed rules into untyped and [check] and fill
  participate in it" — the head's transformation would add `fill` to `fill`'s own body, and
  exempting `SortDomain`'s members would give `?x: T` a second meaning. A typed head does two
  things, though, and the typer's half runs no `check` and no `fill`: `rule bad(?x: Hue) :- ?x <=>
  "junk"` is refused at load, "type mismatch in bad.x (rule-bound): expected Hue, got String". So
  the typer can check a written block's `fill` body with `?x` at the block's type, as it checks
  `bad`, adding nothing to the body, `fill` declared untyped as now (not built; asked of the user
  2026-12-14). The typer types a written `fill` body today: `rule fill(?x) :- ?x <=> hr, 1 <=>
  "a"` in `Hue`'s block is refused, "expected Int64, got String". It infers `?x` from the body,
  and the pass that adds a goal at an inferred type skips a sort's own `fill`
  (`install_inferred_column_bounds`, step 5: "a hand-written domain's clause is its own
  generator"), so `rule fill(?x) :- ?x <=> hr` runs with nothing added: `SortDomain[Hue].fill(?t)`
  answers `hr`. The change is then the typer's alone: `?x` starts at the block's type, not an
  unknown one. Probes: `rustland/target/s3b6/probes/explain/pos/hon.anthill`, `hon2`, `hon3`, `hon4`.
- **Asked by the user (2026-12-14): a provider's work written in a form that can be read** ("the
  question is not in check, but in - what providers should do. And this should be expresses in
  form, which allows reading"). Today a marker's provider has no clause: `Marker.__fill` prints 0
  results, where `Tag`'s prints `__fill(tag(n: ?#0)) :- apply_domain(Int64, ?#0)` and `check(?#0)
  :- nonvar(?#0), checkCase(?#0)`. A call stores the provider as a hidden first argument:
  `rule chk(?x) :- SortDomain[Marker[Int64]].check(?x)` is `chk(?#0) :- apply_check(D, ?#0)`,
  `D = Dictionary(Fillable[Marker[Int64]], SortDomain[Int64], impl: Marker)` printed in full as
  `Dictionary(Dictionary(Dictionary(Dictionary(impl: Int64), impl: Int64), impl: Marker),
  Dictionary(Dictionary(impl: Int64), impl: Int64), impl: Marker)`, its second part the provider
  at `T`; the resolver's whole-type arm does the rest. Two forms were put to the user, both
  rejected the same day:
  - (A) `check(?x) :- nonvar(?x), sort_of(?x, ?S), requires(?S, Marker[T]),
    SortDomain[?S].check(?x)`. A bracket at a variable is refused at load ("a sort's type bracket
    on `anthill.reflect.SortDomain.check` in a rule body is not read … a parameter's `SortDomain`
    is read … through a condition of the provision … or … through a requirement the clause
    states"): a provider found at run time from a type in a variable is the second channel 6b.1
    removed. No `sort_of` exists: `anthill.reflect.typing.entity_of(tag(1), ?S)` answers nothing,
    reading an entity's name off `EntityInfo`. And the marker's question does not need the value's
    own sort's `check`.
  - (B) a clause per `requires` line, `rule Marker.member[T = Int64](?x) :-
    SortDomain[Tag].check(?x)`: "again - we can't unroll T, so (B) is impossible".
  Probes: `rustland/target/s3b6/probes/explain/rep/rep.anthill`, `var.anthill`.
- **Raised by the user (2026-12-14), open: "I think we started all this domains, to avoid getting
  sort from value in runtime. And here it incarnated again."** The form left after (A) and (B),
  `check(?x) :- nonvar(?x), __sort_of(?x, ?S), refines(?S, Marker[T])`, reads the value's sort; so
  does today's whole-type arm (`value_type_term`, then `type_bound_verdict_view`, the comparison
  the kernel's `domain` makes, `domain_holds_by_the_operands_type`). A domain answers from the
  type's side where the type lists its own values: a sort with constructors, `Bool`. Three kinds
  are read from the value's side today: a literal (`Int64`'s `fill` is `domain(?x, Int64)`), a
  function value (its stamped type, 6a), a marker's value (its sort's `requires`, 6b). A marker's
  own list of values is the sorts that require it, the unrolling of `T` the user ruled out. So a
  marker's value is checked from the value's side, or not at run time. Put to the user: keep the
  one read, named and used only where a type cannot list its values; or test a marker type at
  load only, `SortDomain[Marker[…]].check` refused at load as at a type with no domain, 6b's
  marker rows refused.
- **Decided with the user (2026-12-14): a marker type is checked by the typer only** ("No, typer
  only"), after "Why ypu want __sort_of(?x,?s). ?!": the run time never reads a value's sort to
  test one.
  - What I first drew from it, a marker with no `SortDomain`, so that `SortDomain[Marker[…]]` is
    refused at load, the user refused: "Why you want SortDomain[Marker[_]]. refise at load ?".
  - Nor is the rule of a sort with no constructors the answer ("but we have rule for sorts
    without constructors. Why you not use it?"). That rule is the kernel's test,
    `Base.__fill(?x) :- domain(?x, Base)`. As a probe at the marker (reverted) it was one clause
    at the bare name, `Marker.__fill(?x) :- domain(?x, Marker)`: `col(stag("a"))` held at
    `Marker[Int64]`, and `goInt` answered "tag" and "stag". The user: "WE HAVE NO DOMAIN, IT
    SHOULD BE ELIMINATED !!!". So `sort Base end` loses that rule too, with `domain`.
  - Proposed: a sort with no constructors (`Base`, a marker) has a `SortDomain` that tests
    nothing at run time. Its `check` and `fill` wait for a bound value and hold of it. The typer
    checks the type at load.
  - Measured, the typer alone at `rule col(?x: Marker[Int64]) :- true` (probes `typer/`, the
    6b++ build): `col(tag(1))` loads; `col(stag("a"))` LOADS, which the typer misses and the
    run-time test caught; `col(1)` is refused, "expected Marker[T = Int64], got Int64";
    `vals(?t, ?x), col(?x)`, over an untyped `vals` holding `tag(1)`, `stag("a")` and `1`, loads
    and answers "tag", by the run-time test.
  - Asked next: what the typer does where it cannot show the type.
  - The user, before answering it: "But we should have new rule for sorts without constructors",
    and "I'm not sure, that check should wait." A `check` that tests nothing once the value is
    bound has nothing to wait for; so has a `fill` that lists nothing.
  - Measured, the typer at a column typed at a sort with no constructors (probes `typer/`, the
    6b++ build): it refuses a literal, `colB(1)` at `Base`, "expected Base, got Int64"; it
    accepts every constructed value, whatever its sort requires: `col(stag("a"))` at
    `Marker[Int64]`, `colS(tag(1))` at `Marker[String]`, `colO(tag(1))` at `Other[Int64]` and
    `colB(tag(1))` at `Base`, none of which `Tag` or `STag` requires, all load. Only the
    run-time test refused them. So the typer's part of the new rule is new.
  - Draft of the new rule, put to the user (2026-12-14):
    - A sort with no constructors on which no operation is declared, with or without type
      parameters, is checked by the typer alone.
    - Its values are those of the sorts that require it. The typer reads that at load, from the
      value's sort and its parameters: `col(tag(1))` loads; `col(stag("a"))` and `col(1)` are
      refused.
    - A value whose type the typer does not know there, as one from `vals`, a relation with no
      types, is refused. **Decided with the user (2026-12-14): "Refuse at load"**, after the
      expressions were shown: `col(stag("a"))` refused as "expected Marker[T = Int64], got STag"
      (the user: "typer during typecheck will find that stag[A] is not Marker[Int64] and will
      refuse"), and the `?x` of `q(?t) :- vals(?t, ?x), col(?x)` refused as a value whose type
      `vals` does not declare. Measured: over facts alone the typer types a column where every
      fact agrees (`vals(?t, ?x), colI(?t)` is refused, "expected Int64, got String"), and gives
      none where they differ (`colI(?x)`, `colT(?x)` and `col(?x)` all load). The way out, measured
      to load and answer "tag" today: `rule tagVal(?t, ?x: Tag) :- vals(?t, ?x)` and
      `rule q(?t) :- tagVal(?t, ?x), col(?x)`; `Tag`'s test matches the constructor `tag(…)`.
  - The plan for the rule (2026-12-14). **Decided with the user (2026-12-14): "Into 6b++"**: the
    rule is built into 6b++ before its commit, so 6b++'s marker provider and marker rows are never
    committed; its review and back-outs are redone for the new parts.
    1. Derivation. A sort with no constructors and no operation, `Function` and an effect kind
       aside, gets a provider with no condition whose `check` and `fill` hold. `Base`'s
       `__fill(?x) :- domain(?x, Base)` goes, and so do the markers' whole-type test and its
       condition `:- SortDomain[T]` (6b++).
    2. Columns. A column typed at such a sort gets no run-time goal: no `__domain_guard`, no
       `check`, no `fill`. Step 5's inferred check-only column the same.
    3. The typer, case 1. At a position typed at such a sort (a rule column, a query, an entity
       field, an operation argument, a `SortDomain[X].check` or `.fill` citation), a value whose
       sort does not require it, at its parameters, is refused.
    4. The typer, case 2. A value whose type the typer does not know there is refused.
    5. Rows. 6b's, 6b+'s and 6b++'s marker rows and question 9's `Base` rows are rewritten.
    6. Spec. The paragraphs on `sort Base end` and on a marker are replaced by the rule.
  - Measured, the standard library's sorts the derivation reaches with no constructors (a probe
    print in `derive_no_constructors`, removed): the rule covers nine. With no parameter:
    `anthill.cli.Main`, `anthill.logic.Classical.Classical`, `…Constructive.Constructive`,
    `…Minimal.Minimal` and `anthill.prelude.Nothing`. Markers: `anthill.prelude.Effect`,
    `EffectsRuntime`, `Modifiable` and `anthill.realization.runtime.Instance`. Outside it:
    `Function`, and ten effect kinds (`Error`, `Modify`, `Permission`, `Suspension`, `Branch`,
    `External`, `Time.Clock`, `ConsoleInput`, `ConsoleOutput`, `ConsoleError`). No sort requires
    `Nothing`, so the typer refuses every value at it.
    - Nothing tests the value at run time. A column at such a sort has no guard and no test:
      `col(?x) :- true`, where it is now `__domain_guard`, `apply_check` and `apply_domain`.
    - The kernel derives its `SortDomain` with no condition. Its `check` and `fill` hold of any
      value, bound or not: `Marker provides SortDomain[Marker[T]]` with `rule check(?x) :- true`
      and `rule fill(?x) :- true`. `sort Base end` has the same.
  - `Function` (6a's stamped type) and a literal (`Int64`'s `fill`) still read from the value's
    side, each its own question.
- Found before this step and left: a citation of a sort's rule at a type that lacks the sort's
  requirement is refused twice, by the citation check and by the goal's routing (`tvg2/bad8` at
  6b gives both). 6b++ makes more programs reach it (`tvg2/bad1`, which loaded at 6b and answered
  nothing).
- Found 2026-12-14, at 6b too: in a rule of a sort, a check at a type BUILT of the sort's
  parameter, `SortDomain[T = Marker[T = A]].check(?x)` or `SortDomain[T = Option[T = A]].check(?x)`,
  is refused, "a sort's type bracket on `anthill.reflect.SortDomain.check` in a rule body is not
  read", its message asking for the relation "written without the bracket". At the parameter
  itself, `SortDomain[T = A].check(?x)` loads (`lower_parameter_check_goal`), and the same test
  through a typed column, `Wrap[T = Marker[T = A]].el(?x)`, answers. §5.3's 6b+ sentence — a rule
  takes "the `SortDomain` its goals need at its sort's parameters, or at a type built of them" —
  covers the direct goal (probe `target/s3b6/probes/explain/ex2`, its first spelling).
- `spec/one`, `d29`/`d54`: the step before 6c, as decided.
- `UnheldGoal::Grows` still has cases: a type with no domain is taken whole (`HashSet[T = A]`,
  `Spec1[T = A]`), and its recursion at a larger type is refused, "a larger type than its own"
  (probes `grow/g2`, `g3`; the 6b+ row now at `HashSet`). Kept. `Marker[T = A]`'s recursion loads
  (`polym`). A goal at a type with no domain and no recursion loads, its answer conditional
  (`grow/g4`).

## S3b.6b++ — the typer-only rule, built (2026-12-14)

The rule decided above ("No, typer only", "Refuse at load", "Into 6b++"), built over the 6b++
tree. The probe matrix is `rustland/target/s3b6/probes/typer-only/run.sh` (gitignored); its
runs are `before.txt` (6b++ as it stood), `step1.txt` (the run time alone) and `step3.txt`.

- **Derivation** (`fill_derive`): `SortDomainKind::TyperOnly`, `derive_typer_only`. A sort with no
  constructors on which no operation is declared gets a provider with no condition. Its `check`
  and `fill` are one symbol and hold of any value. `Function` and the effect kinds keep their
  test. A later load that gives such a sort an operation is refused, as for the other two tests.
- **Run time**: `lower_apply_domain` holds at once for a typer-only provider. A column written at
  such a type gets no goal (`install_typed_head_domain_goals`). The guard of a column at a type
  parameter, cited at such a type, holds at once (`builtin_type_domain`); so does a query's typed
  variable. So does that column's `check` and `fill`, before their conform reads the value's type
  (`lower_apply_domain`). MEASURED with the typer's part off: the conform refused `1` at
  `Wrap[Marker[Int64]].el` and passed `stag(s: "a")`; now all three of `vals` pass there.
  `provider_type` reads the bare sort.
- **Typer** (`rule_constraints`): at a position typed at such a type —
  - a construction or a call whose type neither unifies with the type nor provides it is refused
    (`constrain_typer_only_at`, `meets_typer_only`);
  - a variable is a demand (`constrain_var_demanded`), so one that only a column of some type
    gives a value is refused (`demands_on_some_type`). Its message says no test at run time reads
    a value there.
  - Positions covered: a rule goal's column, a query's goal, a generic column a bracket puts at
    such a type, a head bound, an entity field, an operation's argument (a demand there already),
    and `SortDomain[X].check` and `.fill`.
- **Measured** (`step3.txt` and the rows added after it):
  - Refused at load, "expected Marker[T = Int64], got STag" and the like: `col(stag("a"))`,
    `colS(tag(1))`, `colB(tag(1))` (at `Base`), `colO(tag(1))`, `SortDomain[Marker[Int64]].check(
    stag("a"))` and `.fill(…)`, `Wrap[Marker[Int64]].el(stag("a"))`, `r(stag("a"))` over `rule
    r(?x) :- col(?x)`, `takeM(stag("a"))` at an operation's parameter, and the query
    `col(stag("a"))`.
  - Refused at load as a value of some type: `vals(?t, ?x)` and then `col(?x)`, a head bound
    `?x: Marker[Int64]`, `check(?x)`, `fill(?x)`, `Wrap[Marker[Int64]].el(?x)`,
    `Fwd[Int64].go(?t)`'s body, `box(v: ?x)` and `takeM(?x)`; and a value through a column at
    `Term` (`rule tv(?t, ?x: Term) :- vals(?t, ?x)`).
  - Load and answer: `col(tag(1))`, `colB(boom("b"))`, `box(v: tag(1))`, `Wrap[Marker[Int64]]
    .el(tag(1))`, `takeM(tag(1))` (1); the way out, `tagVal(?t, ?x), col(?x)` ("tag"), and
    `tagVal(?t, ?x), colBox(box(v: ?x))` ("tag").
  - `col(?x)` and `Wrap[Marker[Int64]].el(?x)` as queries answer once, `?x` unbound: no goal.
- **Back-out switches** (temporary, REMOVED before the commit): `ANTHILL_BACKOUT_TYPER_ONLY`
  derives the 6b++ marker test and `Base`'s outer-type rule again; with it, the matrix's first 32
  lines are `before.txt`'s exactly. `ANTHILL_BACKOUT_TYPER_ONLY_TYPER` turns the typer's part
  off.
- **Found, there before this rule** (each the same with both switches on):
  - An operation body cannot build a value of a sort that requires a marker.
    `operation mk() -> Tag = tag(1)` is refused, "requirement `ty.Marker[T = Int64]` of `ty.Tag`
    cannot be supplied for the construction". A rule body can (`col(tag(1))`).
  - A head bound at `Term` answers nothing. `rule tv(?t, ?x: Term) :- vals(?t, ?x)` is stored as
    `tv(?#1, ?#0) :- domain(?#0, Term), vals(?#1, ?#0)`, and `tv(?t, ?x)` has no solutions where
    `vals` holds three rows. The typer reads a bound at `Term` as saying nothing
    (`says_nothing_of_a_value`). The goal is `install_typed_head_domain_goals`' branch for a
    type with no `SortDomain`, which keeps the kernel `domain`. No row covers a bound at `Term`.
  - In the unoptimized build, `wi_yfd7f_trusted_columns_test::a_list_column_the_clause_does_not_
    type_is_linear` overflows its stack; the optimized build passes it.
- **The wide run** (`ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core`, before the conform fix):
  24 rows fail, all in `wi_tests`, every other binary green. 6b's whole-type rows (11), 6b+'s (2),
  6b++'s (5), S3b.3's two trust rows, `wi_8dxvk`'s `query_domain_answers_an_operation_free_sort_
  by_provision`, and S3.5d's three `Base` rows (question 9). Each is to be rewritten (plan item 5).
- **Open, put to the user (2026-12-14): a misfit at such a type inside a scope.** S3.5c decided
  that nothing is refused in a scope (a negation, a `|` branch): such a goal "fails when it runs"
  (`not(Wrap[T = Int64].el("a"))` holds). At a typer-only type nothing runs. Measured:
  `rule p() :- not(col(stag("a")))` loads and `p()` has no solutions, where 6b++'s run-time test
  made it true; `not(col(1))` the same; `vals(?t, ?x), not(col(?x))` loads and answers nothing,
  where 6b++ answered "stag" and "one". `not(colI("a"))` at `Int64` loads and holds, as S3.5c
  decided. `col(stag("a")) | true` loads and holds, before and now.
  **Decided with the user (2026-12-14): "Refuse in scopes too".** At a type the typer alone
  checks, a misfit in a negation or a branch is refused at load, as outside one. S3.5c's rule
  stays for every other type, where a test runs.
  - Built: `settle_scoped_goals` refuses a goal's misfit at a column of such a type, and judges
    the demands the scope found at one (`typer_only_demands_in_scope`) against the clause's
    variables of some type and the scope's own goals over facts. A `check` or `fill` in a scope
    is carried to the scope's reading (`ScopedGoals::typer_only_tests`), since its stored goal is
    the lowered `apply_check`, no rule goal.
  - Measured (probes `sc_*`): refused, `not(col(stag("a")))`, `not(col(1))`, `vals(?t, ?x),
    not(col(?x))`, `col(stag("a")) | true`, `vals(?t, ?x), (col(?x) | true)`,
    `not(vals(?t, ?x), col(?x))`, `not(Wrap[Marker[Int64]].el(stag("a")))`,
    `not(SortDomain[Marker[Int64]].check(stag("a")))` and `.fill(…)`, `vals(?t, ?x),
    not(SortDomain[Marker[Int64]].check(?x))`, `not(vals(?t, ?x), SortDomain[…].check(?x))`; and,
    already by the walk, `not(colBox(box(v: stag("a"))))`, `vals(?t, ?x), not(colBox(box(v:
    ?x)))` and `not(takeM(stag("a")) = 1)`. Load: `tagVal(?t, ?x), not(col(?x))` and
    `tagVal(?t, ?x), not(SortDomain[Marker[Int64]].check(?x))` (no answer: the test holds of a
    `Tag`), `not(col(tag(1)))`. Unchanged: `not(colI("a"))` at `Int64` loads and holds.
- **A typer-only position narrows nothing** (found by `wi_dapcn_s35d`'s later-provision row):
  `?x <=> boom(why: "b"), SortDomain[T = Base].fill(?x)` made `?x` a `Base`, as a stated position
  takes over from the placeholder `<=>` typed it at. A later load typed the clause again against
  the column step 5 inferred at `Boom`, and refused it, "expected Boom, got Base". Now a variable
  a position typed keeps its type there, and only the type variables the meet fixes are kept
  (`constrain_var_demanded`).
- **A field at such a type is a demand at the type its position fixes**, also where the field
  writes the sort's parameter: `boxT(m: Marker[T = T])` at `BoxT[T = Int64]` and `box2(v: T)` at
  `Box2[T = Marker[T = Int64]]`. Measured before: `vals(?t, ?x), anyBoxT(boxT(m: ?x))` and the
  `box2` twin loaded and answered all three (probes `f2_*`). A variable typed only at a type
  variable nothing fixed is as untyped there. A refusal prints the demanded type as the clause
  leaves it ("expected Marker[T = Int64]", where it printed "expected ?_").
- **Not caught, the same at an operation's argument before this step** (probes `d*`, `e*`):
  a value of some type that reaches the position through another variable or a generic position.
  - `vals(?t, ?x), ?y <=> ?x, col(?y)`, `vals(?t, ?x), col(?x), anyRel(?x)` over an untyped
    `rule anyRel(?x) :- true`, and `vals(?t, ?x), ?y <=> idM(?x), col(?y)` over `operation
    idM[A](x: A) -> A = x` load, and answer all three.
  - At `operation takeI(x: Int64) -> Int64 = x + 1`, the direct `vals(?t, ?x), ?r <=> takeI(?x)`
    is refused ("a value of some type"), and the three same flows load. At run time `takeI` is
    handed the `Tag`: "`ty.takeI` could not be evaluated by the resolver: type mismatch: expected
    Int64, got Node and Int64".
  - The demand is cleared by any position that types the variable, a generic one included, and
    is read only on the variable the column of some type wrote.
  - At a type with constructors whose argument is a sort the typer alone checks (probes `g*`):
    over `fact lvals("l", cons(head: stag("a"), tail: nil()))` and `fact lvals("i", 1)`,
    `lvals(?t, ?x), colL(?x)` with `rule colL(?l: List[Marker[Int64]]) :- true` loads and
    answers "l"; so does `SortDomain[List[Marker[Int64]]].check(?x)` there, and a column at
    `Box2[Marker[Int64]]` over `box2(v: stag("a"))`. `List`'s test reads that the value is a
    list, and at each element `Marker`'s `check` holds of any value. The construction is refused
    (`colL(cons(head: stag("a"), tail: nil()))`, "expected Marker[T = Int64], got STag"), and so
    is a relation typed `List[STag]` there.
  - At 6b+ (the switch `ANTHILL_BACKOUT_TYPER_ONLY=1`) the run time's whole-type test answered
    each of these right: "tag" alone for the three flows, nothing for the three `g` programs.
  - Caught: a rule relation of some type (`rule src(?x) :- vals(?t, ?x)`, then `src(?x),
    col(?x)`), refused at load; `vals(?t, ?x), ?x <=> tag(?n), col(?x)` loads and answers "tag".
  - **Decided with the user (2026-12-14): "Yes, in 6b++".** Refused at load: a value of some
    type whose type, as the clause leaves it, has a part at a sort the typer alone checks, where
    no test at a type with no such part narrowed it.
- **Built: the flow judge** (`unnarrowed_typer_only_part`). The clause records where it reads a
  variable's value at a type (`ClauseConstraints::value_reads`): a test the run time makes (a
  relation's column at a type, a head's bound, `SortDomain[T = X].check`, `<=>` or `===` against
  a side that is no variable), and a position at a typer-only type, which is no test. A column at
  a variable nothing fixed yet, or at `Term`, is no test. A type's typer-only part is the type
  itself or a type argument or tuple field at any depth, not inside a function type
  (`typer_only_part`). The judge runs for the clause (`demands_on_some_type`), for each scope
  against the typing around it, and for a query's copy (`typer_only_at_some_type`). Refused at
  the first test short of the part, else at the first typer-only position, else at the column of
  some type. A message names the part: "no test at run time reads a value at
  `Marker[T = Int64]`, a sort the typer alone checks; a test at a type that names no such sort
  narrows `x` first".
  - Measured (probes `d*`, `g*`, `k*`): refused, the three flows (`d1` and `d6` at `vals._2`,
    `d2` at `col._1`), the three nested programs (`g1` at `colL._1`, `g6` at `check._1`, `g2` at
    `colB2._1`), a head's bound at `List[Marker[Int64]]` over `lvals` (`g5`), and in scopes:
    `vals(?t, ?x), anyRel(?x), not(col(?x))`, `not(lvals(?t, ?x), colL(?x))`,
    `vals(?t, ?x), ?y <=> ?x, not(col(?y))`, `vals(?t, ?x), (col(?x) | colT(?x))`.
  - Load, as before: `vals(?t, ?x), col(?x), colT(?x)` and the reverse ("tag"),
    `vals(?t, ?x), ?x <=> tag(?n), col(?x)` ("tag"), `tl(?t, ?x), colL(?x)` over a relation of
    `List[Tag]` ("t"), `vals(?t, ?x), not(colT(?x), col(?x))` ("stag", "one"),
    `vals(?t, ?x), colT(?x), not(col(?x))` (nothing).
  - At `Int64` nothing changed: `vals(?t, ?x), ?y <=> ?x, ?r <=> takeI(?y)` and the other two
    flows still load and fail when run (older than this step).
  - The full probe matrix before this judge (`step6.txt`) has the same verdicts in `step7.txt`.
  - Not measured yet: a query of two goals (`vals(?t, ?x), col(?x)` through `kb.resolve`). The
    CLI takes one goal.
- **Found, not caught: a sort's parameter fixed at a typer-only type** (probes `m*`). Over `sort
  Fwd[A]` with `rule go(?t) :- vals(?t, ?x), Wrap[A].el(?x)` (6b+'s own example), the citation
  `Fwd[Marker[Int64]].go(?t)` loads and answers all three, in a rule body and as a query. So do a
  head's bound at the parameter (`sort Box3[T]`, `rule pr(?t, ?x: T) :- vals(?t, ?x)`, cited as
  `Box3[Marker[Int64]].pr(?t, ?x)`) and `SortDomain[A].check(?x)` in such a rule. At 6b+ each
  answered "tag" alone. The clause's test at `A` reads the value with the `SortDomain` the
  citation passes, and at `Marker[Int64]` that `check` holds of any value. `Fwd[Int64].go(?t)`
  answers "one", and a rule whose value the citation types (`rule go(?x: A) :- Wrap[A].el(?x)`,
  cited with `tag(1)`) holds, as at 6b+.
  - **Decided with the user (2026-12-14): "Yes, at the citation".** Refused at load: a citation
    that fixes a parameter of a sort at a type with a part the typer alone checks, where a clause
    it cites narrows a value of some type only with a test at that parameter.
- **Built: the reliance.** A clause RELIES ON a parameter of its sort when a value of some type
  is narrowed only by tests at types that name the parameter, or when the clause leaves the value
  at such a type with no test (`SomeTypeVerdict::ReliesOn`). A column at a parameter of the
  clause's sort now counts as a test; a column at a variable nothing fixed is still none. The
  clause's typing writes the parameters on the KB (`KnowledgeBase::typer_only_reliance`), scopes
  included. Before any goal is routed, the routing carries them, to a fixed point, to a clause
  that cites such a clause at a type naming its own parameter: a goal with no bracket in the same
  sort, or a bracket over the clause's own parameter in another sort
  (`route_typer_only_reliance`, `KnowledgeBase::typer_only_reliance_routed`). A citation that
  fixes a relied-on parameter at a type with a typer-only part is refused:
  - a goal of a rule body or of a query, where it is routed (`typer_only_citation_refusal`);
  - a citation in an operation's body or a `const`'s, where it is typed
    (`typer_only_functional_citation`); the rule sweep runs before the bodies.

  The message: "expected a type for `Fwd`'s `A` that names no sort the typer alone checks, where
  `go` reads a value of some type at `A` alone, got `Marker[T = Int64]`, and no test at run time
  reads a value at `Marker[T = Int64]`, a sort the typer alone checks: the test there holds of
  any value".
  - Measured (probes `m*`, `step8.txt`). Refused: `Fwd[Marker[Int64]].go(?t)` in a rule (`m1`)
    and as a query (`m7`); the head's bound (`m4`); `SortDomain[A].check(?x)` (`m5`); a nested
    type, `Fwd[List[Marker[Int64]]]` (`m9`); a carried clause, `rule go2(?t) :- go(?t)` cited as
    `Fwd[Marker[Int64]].go2(?t)` (`m8`); across sorts, `sort Fwd2[B]` with `rule go2(?t) :-
    Fwd[B].go(?t)` cited as `Fwd2[Marker[Int64]].go2(?t)` (`m12`); a test on `?y` after `?y <=>
    ?x` (`m13`); a test inside `not` (`m14`); `Fwd[Marker[Int64]].go.takeN(5).length()` in an
    operation's body (`m10`, which answered 3) and in a `const` (`m18`).
  - Load, as before: each at `Int64` ("one"; `m10b` answers 1); `Fwd6[Marker[Int64]].go(tag(1))`
    with `rule go(?x: A)` (`m6`, true); `vals(?t, ?x), Wrap[A].el(?x), colT(?x)`, where `colT`
    at `Tag` narrows the value (`m15`, "tag").
  - The rest of the matrix has the verdicts of `step7.txt`. The selected rows: the same 23 fail.
  - No clause of the standard library relies on a parameter, so the carrying pass walks nothing
    there (measured with a temporary print, removed).
- **Found, not caught: an operation that passes a relied-on parameter.** A generic operation
  `operation cnt[X]() -> Int64 effects {Error, Error[EmptyStream]} requires SortDomain[X] =
  Fwd[X].go.takeN(5).length()` cites `go` at its own `X`, and `cnt[Marker[Int64]]()` loads and
  answers 3 (`m11`; `cnt[Int64]()` answers 1). So does a member operation of `Fwd`,
  `operation cntIn() -> … requires SortDomain[A] = go.takeN(5).length()`, called as
  `Fwd[Marker[Int64]].cntIn()` (`m16`). The call builds `SortDomain[Marker[Int64]]` for the
  operation's `requires`, and its `check` holds of any value. At 6b+ (the switch
  `ANTHILL_BACKOUT_TYPER_ONLY=1`) both answered 1, the `tag` row alone, as `m10` did: the gap is
  this step's. A rule body cannot write the call (`cnt[…](…)` there is refused, older).
  - **Decided with the user (2026-12-14): "Yes, at the call".** An operation relies on a
    parameter, its own or its sort's, where its body cites a clause that relies on a parameter
    at a type that names it, or calls an operation that relies on one there. A call that fixes
    such a parameter at a type with a part the typer alone checks is refused at load.
- **Built: the call check** (`typing/typer_only_calls.rs`). A typer run keeps a record
  (`KnowledgeBase::typer_only_run`). As each body is typed, the record takes:
  - a citation of a relation in an operation's body or a `const`'s that fixes a parameter of the
    relation's sort at a type that names a parameter of the writer's, or that has a typer-only
    part (`note_typer_only_citation`);
  - a call of an operation, or a reference to one as a function value, that fixes a parameter
    of the callee's own or of its sort's the same way (`note_typer_only_call`, from `apply.rs`
    and `eta.rs`).

  At the end of the run (`settle_typer_only_calls`, after `type_constraint_goals`), an operation
  relies on what the clauses its body cites rely on. Then it relies on what the operations it
  calls rely on, to a fixed point (`KnowledgeBase::typer_only_op_reliance`). Then each recorded
  citation and call is judged. The citation check of functional code
  (`typer_only_functional_citation`) moved there too: a body can be typed before the rules'
  reliance is routed (a call in a rule body, a body typed on demand). A pass that types a body
  again, or types a sealed load's body aside, takes back what it recorded
  (`truncate_typer_only_run`): a sealed load judged its own calls. Outside a run, a call is
  judged where it is typed. The message: "expected a type for `cnt`'s `X` that names no sort
  the typer alone checks, where `cnt` passes `X` to a clause that reads a value of some type at
  it alone, got `Marker[T = Int64]`, and no test at run time reads a value at
  `Marker[T = Int64]`, a sort the typer alone checks: the test there holds of any value".
  - Measured (probes `m*` and `n*`; `step9-before.txt`, `step9.txt`). Over `$FWD`, which adds to
    `Fwd[A]` the members `cntIn() requires SortDomain[A] = go.takeN(5).length()` and
    `cntIn2() requires SortDomain[A] = cntIn()`, and beside it `cnt[X]()` and `cntOf[X](x: X)`,
    each `requires SortDomain[X] = Fwd[X].go.takeN(5).length()`. Refused at load, where each
    answered 3:
    - `cnt[Marker[Int64]]()` (`m11`) and `Fwd[Marker[Int64]].cntIn()` (`m16`);
    - a call that passes its parameter on, `via[Y]() requires SortDomain[Y] = cnt[Y]()` called
      as `via[Marker[Int64]]()` (`n1`);
    - a sibling member, `Fwd[Marker[Int64]].cntIn2()` (`n2`, "`Fwd`'s `A`");
    - across sorts, `sort Fwd2[B]` with `viaB() requires SortDomain[B] = cnt[B]()`, called as
      `Fwd2[Marker[Int64]].viaB()` (`n3`, "`Fwd2`'s `B`");
    - a caller written above its callee (`n4`);
    - a call in a rule body, `?n <=> Fwd[Marker[Int64]].cntIn()` (`n8`);
    - a nested type, `cnt[List[Marker[Int64]]]()` (`n11`, which answered 0);
    - a parameter the call infers from an argument, `cntOf(m)` with `m: Marker[Int64]` (`n10c`);
    - a function value, `app(cntOf, m)` with `m: Marker[Int64]` (`n6c`).

    A `const` with `cnt[Marker[Int64]]()` (`n5`) is refused by this check first, and then, as
    before, for calling an operation with effects. Each call at `Int64` answers 1 (`m10b`,
    `m11b`, `m16b`, `n1b`, `n2b`, `n3b`, `n8b`). `m10` and `m18` keep their message.
  - The whole matrix with the call check and the fix below (`step10-release.txt`, the release
    CLI): every case of `step8.txt` has its verdict and answer there, but `m11`, now refused.
  - The selected rows (`v69ps shed7 hwd8a yfd7f dapcn 8dxvk`): the same 23 fail. The whole of
    `anthill-core` with the call check and the fix below (`ANTHILL_TEST_OPT=2 scripts/test.sh -p
    anthill-core`): 10765 pass and those 23 fail, in `wi_tests`; every other binary is green.
  - A stdlib load records every call it types and judges none: no clause of the standard library
    relies on a parameter. MEASURED (the release CLI, three rounds of eight loads, interleaved):
    0.570 s a load with the record, 0.571 s with it turned off.
- **Found and fixed: a membership test answered at a wider type.** Over `sort Marker[T] end` and
  `sort Tag { entity tag(n: Int64) requires Marker[Int64] }`, `Tag`'s own `SortDomain` provider
  fails: its `requires Marker[Int64]` asks for a provider of `Marker[T = Int64]`, and none is
  written. `Marker`'s provider, which has no condition since this step, then answered
  `SortDomain[T = Tag]` through `Tag <: Marker[T = Int64]`.
  - Measured: the dictionary built for `SortDomain[T = Tag]` was
    `Dictionary(Dictionary(impl: Marker), impl: Marker)`. `SortDomain[Tag].check(1)` and
    `.check(stag("a"))` held. `SortDomain[Tag].fill(?x)` answered `?x` unbound. `cnt[Tag]()`,
    `cntOf[Tag](m)`, `cntOf(m)` with `m: Tag`, `app(cntOf, m)` and `Fwd[Tag].cntIn()` answered
    3, where one value of `vals` is a `Tag`. At 6b+ each was refused at load.
  - Fixed: a provision answers `SortDomain[T = τ]` or `Fillable[T = τ]` only where it is
    written at `τ`'s sort (`written_at_the_asked_sort`, read in `candidates_at`). A constructor
    names its sort. A type that names no sort (a type parameter, an arrow, a tuple, `Nothing`)
    is matched as before.
  - Measured after: each is refused at load, as at 6b+, and as `eq` at `Tag` is: "no provider
    answers `ty.Marker[T = Int64]` (no impl provides ty.Marker; declare `provides ty.Marker[…]`
    on the carrier or on a witness sort)". With `sort MP { provides Marker[T = Int64] }`
    written, all of it loads: `SortDomain[Tag].check(1)` has no solution, `check(tag(1))`
    holds, `eq` at `Tag` answers, and an operation builds `tag(1)`. Unchanged: `Fwd[Tag].go(?t)`
    and a generic rule at `Tag` answer "tag"; `TypeValue[T = Tag]` is refused, as before.
  - The same unmet requirement is why an operation body cannot build `tag(1)` and why `eq` at
    `Tag` is refused (found above, there before this rule). A sort that requires `Base`, which
    has no parameter, asks for no provider, and all three load.
- **Found, there before: a rule body that calls an operation at its sort's parameter** (`n7`).
  `sort S[B] { rule r(?n) :- ?n <=> Fwd[B].cntIn() }`, cited as `S[Int64].r(?n)`, loads and
  fails when it runs: "`ty.Fwd.cntIn` could not be evaluated … apply_check(Var, tag(n: 1), Var,
  Var)". At 6b+ the same. The rule takes no `SortDomain[B]` for the call. The call check does
  not carry the operation's reliance to the rule, so `S[Marker[Int64]].r(?n)` loads too, and
  fails when it runs as `S[Int64]` does.

## S3b.6b++ — one search for every `requires`, measured (2026-12-15)

Decided with the user (2026-12-15), after "How Marker[Int64] differ from any other sort ?",
"Why only subtyping ?" and "we have one search of providers. WHY YOU HAVE DIFFERENT CASES ?!":
"Yes, one search". Every `requires` of a sort with no constructors searches for a provider.

- **The exception removed.** `clause_is_dispatchable` (`typing/requires.rs`) skipped the search
  where the required sort has no type parameter and no operation (`requires Base`, `requires
  anthill.cli.Main`), and answered with the sort itself (`typing/synth.rs`, the leaf). It came
  from WI-20260921-28TAT, written for `sort Narrow requires Boom` over a data sort, which no
  provider can supply. A `requires` of a data sort is refused at load since proposal 074 stage
  5. The spec reads `requires` one way (§8.2). Built: the predicate is `!sort_is_data`, with a
  TEMP back-out switch `ANTHILL_BACKOUT_ONE_SEARCH`.
- **Measured before it was built** (a temporary switch, the same program at each required sort;
  `Tag` with `entity tag(n: Int64)`, `rule isBase(?x: Base) :- true`, `operation mk() -> Tag =
  tag(1)`):

  | `Tag` requires | before | one search |
  |---|---|---|
  | `Base`, nothing provides it | loads; `isBase(tag(1))` true, `mk()` = `tag(n: 1)` | refused: "no impl provides ty.Base" |
  | `Base`, with `sort BP { provides Base }` | loads | loads, the same answers |
  | `Marker[Int64]`, nothing provides it | refused: "no impl provides ty.Marker" | refused |
  | `examples/classic-mini/ancestor` | runs: `12 3 1` | fails at run: "no impl provides anthill.cli.Main" |
  | `examples/classic-mini/map-colouring` | runs: `6 3` | the same |

  `Chan[T] requires Sendable[T]` with `sort SendInt { provides Sendable[T = Int64] }`: `chan(1)`
  loads and `chan("a")` is refused ("`anthill.prelude.String` provides no `ty.Sendable`"), before
  and under one search. A rule that searches only where the sort declares an operation or a rule
  member loads `chan("a")`: the search is what refuses `Chan[String]`. The stdlib loads under one
  search.
- **The whole workspace under one search** (`scripts/test.sh`, `one-search-full.log` beside the
  probes). The 23 known failures fail as before. New failures:
  - `anthill-core`: 72 (`parse_tests` 2, `wi_tests` 70). 68 are a fixture's `sort Narrow requires
    Wide` meaning "a Narrow is a Wide", `Wide` a sort with no parameter and no operation (`Wide`,
    `Shape`, `Animal`, `Base`, `Spec`, a parameterless `Marker`), now "no impl provides Wide".
    Three (`wi_sqzpq_type_pattern_test`, `Cat requires Animal`) answer `true` where `false` was
    pinned for a type pattern read through a requirement slot. One (`wi_m32c2`, an operation's
    `requires Sp`) is "ambiguous among providers: Car, Van", where `Sp` was not searched.
  - `anthill-cli`: 10, every one an app that writes `requires anthill.cli.Main`.
  - `anthill-todo`: 240, its app writes `requires anthill.cli.Main`.
  - 65 `.anthill` files in the repo write `requires anthill.cli.Main` (45 of them design probes
    under `docs/design/spec-carrier-set/`). The CLI finds an app by that line (`anthill-cli/src/run.rs`,
    `find_main_providers`). Proposal 028 wrote it `provides anthill.cli.Main`: "`MyApp provides
    Main` means `MyApp` is a subtype of `Main`".
- **`provides` in place of `requires`, measured.** `sort Tag … provides Base` makes `isBase(tag(1))`
  true. `sort Tag … provides Marker[T = Int64]` does not: "expected Marker[T = Int64], got Tag".
  And `wi_rdns4_shared_row_tail_test`'s control, which passes before and under one search, pins
  that with `Circle provides Shape` a handler of `Error[Shape]` does not catch `Error[Circle]`: "a
  provider is no subtype".
- **Decided with the user (2026-12-15): "Add a provider".** A program that means "a Narrow is a
  Wide" keeps `requires Wide` and writes a provider of `Wide` (`sort WideProvider { provides
  Wide }`). Built: the stdlib writes `sort anthill.cli.MainProvider { provides anthill.cli.Main }`
  (`stdlib/anthill/cli/main.anthill`), and the four `classic-mini` apps run again (`12 3 1`, `6 3`,
  `2`, `27 12`). The 17 fixture files whose programs refine such a sort got a provider of it.
- **Measured after the providers** (the failed files rerun): 72 → 39 in `wi_tests`, 2 → 1 in
  `parse_tests`. What is left:
  - **A provided sort loses its `TypeValue`.** `TypeValue` is derived "for a sort that is no spec",
    and a sort something provides is a spec. So with `WideProvider` written, `Error.reify` at `Wide`
    is refused: "`TypePattern[T = test.reify.Wide]` cannot be supplied … its one row is
    `TypeValuePattern`'s, which answers wherever the type has a `TypeValue`". 33 rows (the error
    boundaries and type patterns at a refined sort: `wi_9wvt7_error_reify` 20, `wi_bdvyw` 7,
    `error_row_admits` 2, `wi_atvc1` 2, the variance row of `typing_test`, …). The same before one
    search: `TypeValuePattern.admits[T = Animal](Cat)` with `sort AnimalProvider { provides Animal }`
    is refused with the exception in place too.
  - **A silent wrong answer where nothing provides the refined sort.** `sort Animal end`, `sort Cat {
    requires Animal; entity cat }`: `TypeValuePattern.admits[T = Cat](Animal)` answers `true` under
    one search, `false` with the exception (both through a slot, `admitsAt[P = Cat](Animal)`, and
    called directly). The load does not refuse it, though nothing provides `Animal`. The three
    `wi_sqzpq` rows. WI-20260921-28TAT's comment names this hazard: "an unresolved op-scoped dep is a
    SILENTLY absent slot".
  - `wi_m32c2`: `operation req[A](a: A, xs: List[T = Sp]) -> Int64 requires Sp[A]`, `Sp` a sort with
    values of its own and two providers (`Car`, `Van`): "constructing `Sp` is ambiguous among
    providers". The bracket `[A]` picks none.
  - With the stdlib's provider: `anthill-cli`'s `cli_tests` 335 pass, 0 fail (10 failed under one
    search before it); `anthill-todo`'s `cmd_tests` 306 pass, 0 fail (240 failed). No app file
    changed. One `review7` program had been missed; it got its provider after this rerun.
- **`TypeValue` is not a provision** (the user, 2026-12-15: "For each type we can generate
  TypeValue. That's all. Why you think, that it should correlate with provider … that List
  provides TypeValue[List[T]] ?!!! I don't think so"). Today the loader stores a `provides
  TypeValue` fact per sort (`type_value_derive.rs`; spec §5.4, "Every `TypeValue` instance is
  derived", proposal 065 §2), and a call finds it by the provider search. Measured, with
  `sort Animal end` and `sort Cat { requires Animal; entity cat }`:
  - `SortProvidesInfo(sort_ref: Animal, spec: ?p)` answers `TypeValue[T = Animal]`, `SortDomain`,
    `Fillable`. With `sort AnimalProvider { provides Animal }` added, `TypeValue` is gone: the loader
    stores none for a sort a `provides` names.
  - `type_value[T = Cat]()` answers `Animal` under one search, `Cat` with the exception. Cat's own
    stored fact carries Cat's `requires`, which nothing provides, so the search answers with
    `Animal`'s fact, a `Cat` being an `Animal`. The three `wi_sqzpq` rows are this.
  - Built from the type, as a tuple's and an effect row's already are (`synth.rs`
    `tuple_instance`, `row_type_value_instance`), none of the three can happen. Not measured yet:
    what reads the stored facts (the `TypeValue` builtin reads the dictionary by position after
    the carrier's own `requires`; `SortDomain`'s and `TypePattern`'s conditions;
    `derived_type_value_carriers`).
- **Decided with the user (2026-12-15): "Next step, with search".** 6b++ is finished without one
  search. The step after it makes `TypeValue` from the type the call names, with no stored
  `provides TypeValue` fact, and turns one search on, which needs it.
  - **Set aside, to resume there:** `docs/measurements/077-s3b/one-search.patch` (18 files: the
    predicate in `typing/requires.rs` with its back-out switch `ANTHILL_BACKOUT_ONE_SEARCH`, the
    stdlib's `anthill.cli.MainProvider`, and a provider in each of the 16 fixture files listed
    above; `git apply` it on the tree 6b++ commits). The working tree is back to the exception:
    the four `classic-mini` apps run, `type_value[T = Cat]()` is `Cat`, `requires Base` loads.
  - **What the step owes, from the measurements above:** `TypeValue` made from the type, so a sort
    a `provides` names keeps it and `Cat`'s is never `Animal`'s (the 35 error-boundary and
    type-pattern rows, the three `wi_sqzpq` rows); `wi_m32c2`'s `requires Sp[A]` over a sort with
    values of its own and two providers; the spec text of §5.4 ("Every `TypeValue` instance is
    derived") and §8.2 (a requirement of a sort with no operation); and a whole-workspace run.
  - **What derivation is** (the user, 2026-12-15, for the step above): "What mean derivation in
    programming languages -- we have code which do something based on Type and we write this code
    in program. (In scala - it is usually companion object). Then compiler call this code, when
    deriving is needed. Usually, deriving initiated at call site, when it needed, not when type is
    written." So the step makes `TypeValue[T = τ]` where a call needs it, from `τ`, by code written
    once for every type, and stores nothing when a sort is declared. The loader's `SortDomain`
    providers are also written per sort when the sort loads (`sort_domain_derive`, `fill_derive`):
    the same question, to bring to the user when the step reaches it.

## S3b.6b++ — the rows rewritten (2026-12-15)

The typer-only rule moved 23 rows of `wi_tests` (the wide run above). Each is rewritten so it
drives what the step does now, and says at its site what it asserted before.

- **A sort's values that provide a marker** (found rewriting `wi_8dxvk`'s row, WI-20261113-2KSAA:
  an operation-free sort has its providers' values). Over `sort Marker[T] end` and
  `namespace anthill.prelude.Int64 … provides Marker[Int64]`, the typer refused `1` at
  `Marker[Int64]`: "expected Marker[T = Int64], got Int64". It read a provision only at a sort
  with abstract values (`abstract_carrier_of`), which needs an operation of the sort's own, and a
  marker has none. Measured (the debug CLI, three modes: as built, the typer's part off, the run
  time's and the typer's part off):
  - refused in all three: a head bound with `?x <=> 1` (`v6`), `colMI(1)` (`v8`);
  - refused as built, loaded with the typer's part off: `SortDomain[Marker[Int64]].check(1)`
    (`v7`), a regression of this step;
  - loaded in all three: an operation's body field and argument (`v10`, `v11`).
- **Fixed** (`meets_typer_only`): at a sort the typer alone checks, the provisions of the sort are
  read too, so a value of a sort that provides it meets it. A literal goes through the same test
  (`constrain_typer_only_at`), and keeps its own type. A variable whose trial at the type fails
  takes the provision the same way (`constrain_var_demanded`). Measured after: `v6`, `v7`, `v8`
  load (`viaLit` 1, `chkMI` 1, `oneMI` 1); `true` there is refused, "got Bool"; `1` at
  `Marker[Bool]` is refused, "expected Marker[T = Bool], got Int64"; with no provision, `1` is
  refused, "got Int64". The other probes have their verdicts (`after-fix.txt`).
- **Found, there before: a call's result at the marker.** `colMI(one())` with
  `operation one() -> Int64 = 1` is refused, "type mismatch in one.return (op-return): expected
  Int64, got Marker[T = Int64]", in all three modes. The call's result is typed at the column's
  type before the provision is read. Not fixed here.
- **The rows, file by file** (all 84 of the selection pass, `rewrite-run1.txt`):
  - `wi_v69ps_s3b6b_whole_type_test_test` (17 rows, 11 had failed). A row at a function type keeps
    its run-time test. A row at a marker asserts what the typer does there now: a value of a sort
    that requires the type loads, another sort's is refused naming it ("expected Marker[T =
    String], got …"), a value of some type is refused ("no test at run time reads a value at …,
    a sort the typer alone checks"), and a column there answers once, the value unbound. The later
    load's message is "`s3b6b.Marker`'s domain is the typer's test alone". The provided marker
    (`Int64 provides Marker[Int64]`) has its own row.
  - `wi_v69ps_s3b6pp_provider_chains_test` (5 rows): each tells two types apart through a function
    type in place of a marker: `operation fI(x: Ph[T = Int64]) -> Int64` tested at
    `(Ph[T = Int64]) -> Int64`, and the same for `Tag[F = List]`, `SortedSet[…, O = ByLength]` and
    `Vec[…, N = 3]`. The recursion row is at `(A) -> Int64`, renamed
    `a_recursion_at_a_larger_type_over_a_function_type_loads`. Each answer is the one probed.
  - `wi_v69ps_s3b6p_implicit_domain_test` (2 rows): `goF` reads at `(A) -> A` over `inc` and
    `shout`, in place of `goM` at `Marker[A]`; `cntF` in place of `cntM`, with the same two
    refusals.
  - `wi_v69ps_s3b3_typechecked_arguments_test` (2 controls): `Figure` is typer-only, so its column runs no
    test and nothing is trusted (0, where 1 and 2 were). No sort is left at which a domain holds
    every value of a narrower type. A binder's trust keeps its own row (`allColours`).
  - `wi_dapcn_s35d_sort_with_no_constructors_test` (2 rows, 1 renamed): `Base`'s `fill` answers
    once, unbound, with no goal left; the count at `Base` is 1, where it raised the flounder; the
    `Int64` twin keeps the flounder, the control. `?x <=> 1` before `SortDomain[T = Base].fill(?x)`
    is refused at load, "expected Base, got Int64".
  - `wi_8dxvk_rule_requirements_test` (1 row): `viaM(?x: Marker) :- ?x <=> 1` answers 1 by
    `Int64`'s provision; `true` there, and a value read from `src`, are refused; without the
    provision `1` is refused. The kernel `domain` query stays refused.
  - New, `wi_v69ps_s3b6pp_typer_only_test` (10 rows, from the probe matrix): constructions at each
    position, refused and (the control) held; a column that runs no test; a value of some type at
    each position; the way out; scopes; the flow judge; the citation check; the call check (each
    call at `Int64` runs and counts 1); the membership test, with and without `sort MP` providing
    `Marker[Int64]`.
- **The spec text the step owes** (`docs/kernel-language.md`, to put to the user one change at a
  time after the gate). Each sentence below is 6b's and is no longer true:
  - §5.3, "A sort with no constructors and no type parameter has the same `fill`" … "It refuses a
    value of another sort, and waits on an unbound one": `Base` is the typer's alone now.
  - §5.3, "A sort with no constructors and one or more type parameters tests the whole type" …
    "`Marker provides SortDomain[T = Marker[T = T]] :- TypeValue[T = T]`" … "keeps its
    conformance guard alone": a marker is the typer's alone; `Function`'s provider is built from
    the `SortDomain` of `A`, `B` and `E`, not their `TypeValue`.
  - §5.3, "Other sorts with no constructors have no domain yet … A sort with type parameters and
    a rule member is a spec too": a sort with rule members and no type parameter is the typer's
    alone too.
  - §5.3, "So is the `check` of a sort with no constructors": it holds of any value.
  - §5.3, "A type whose parameter has no `TypeValue` has none either: `Marker[T = Term]`,
    `(Term) -> Int64`": a parameter with no `SortDomain`.
  - §5.3, a rule's implicit `SortDomain` "or at a type built of them (`Marker[T = A]`)": the
    example becomes `(A) -> A`.
  - New: every provider is built from its parameters' providers (a constructor parameter, a
    value in a bracket, a named requirement's parameter, an effect row); what the typer refuses at
    a sort it alone checks (a construction, a value of some type, a flow, in a scope, a citation,
    a call); a sort's provision read there; a membership test answered at its type's own sort.
- **Back-outs (MEASURED 2026-12-15).** One build; `docs/measurements/077-s3b/
  s3b6pp-typer-only-backouts.sh` runs the selection (`wi_v69ps`, `wi_dapcn_s35d`,
  `wi_8dxvk_rule_requirements`: 133 rows, all passing with no switch) once per switch: the
  typer-only rule's own, read from the environment, and `s3b6pp-backouts.py`'s letters, put in and
  taken out again. Each row's site names what fails it.

  | switch | what it backs out | fails |
  |---|---|---|
  | [TO] | the marker's whole-type test and `Base`'s outer-type test derived again, as at 6b+ (the typer's part keys on the provider, so it is off too) | 23: every marker row of 6b's file (10); the typer-only file's but its two controls and the membership row (7); `dapcn`'s three `Base` rows; `s3b3`'s two trust controls; `8dxvk`'s row |
  | [TT] | the typer's part alone | 17: the same, but the later-load row of each file, `dapcn`'s `its_fill_generates_nothing_and_tests_nothing`, `s3b3`'s controls and the typer-only file's column row, which test the run time |
  | [TF] | the flow judge | 3: the typer-only file's flow, citation and call rows (a clause relies on a parameter by the judge's verdict) |
  | [CI] | the citation check | the typer-only file's citation row |
  | [CA] | the call check | the typer-only file's call row |
  | [ME] | a membership test answered at its type's own sort | the typer-only file's membership row |
  | [TP] | a typer-only sort's provisions read | 6b's provided-marker row; `8dxvk`'s bare `Marker` passes (the provision is taken there without this branch) |
  | [C] [K] [O] [1] [E] [R] [X] [G] [H] [D] | as in "S3b.6b++ — back-outs" | as there; the function-type rows fail what their marker rows failed; [O] also fails `wi_dapcn_s35d_refused_at_load_test`'s slot row (that file was not in the earlier selection) |
  | [P] | as there | 14: the five chain rows at the arrow, the function field, 6a's three, 6b's three function rows, 6b+'s two |
  | [W] | as there | none: the recursion row reads at `(A) -> Int64` now, which the switch does not reach |

  The runner's first version reverted the letters from the wrong folder (its trap ran in
  `rustland/`); they were reverted by hand and the trap fixed. No source change was left behind:
  `S3B6PP_BO` is read nowhere.

## S3b.6b++ — the review (2026-12-15)

`/code-review high` over the step's working tree: six findings, five fixed, each fix measured
on the debug CLI and, for a fault, pinned at a row with its back-out.

1. **A variable at a field the typer alone checks was not refused** (`constrain_application`).
   `?x <=> stag("a"), ?y <=> box(v: ?x)` with `box(v: Marker[Int64])` LOADED, while the same
   construction written at the field was refused: the variable's branch dropped the failed trial
   and relied on `argument_fits_field`, which reads no variable. Now refused, "box.v
   (entity-field): expected Marker[T = Int64], got STag"; `?x <=> tag(1)` there loads and holds.
   Row: `a_construction_of_another_sort_is_refused_where_it_meets_the_type` (back-out [FV] fails
   it alone); control `a_construction_of_a_sort_that_requires_the_type_holds` (`p8`).
2. **A head's bound at the sort's parameter broke 6b+'s implicit `SortDomain` read** (a fault of
   the committed 6b+, `ff221671e`, found while checking finding 3). In `sort Fwd16[B]`,
   `rule go(?t, ?y: B) :- Fwd[B].go(?t)` was refused, "cites `s3b6t.Fwd.go` at a type nothing in
   it fixes", at the last commit and in the tree: the bound puts `B` in the clause's frame, the
   goal's type reached the read as a frame slot (`DeBruijn(0)`), and neither `citation_fixes`
   nor `type_in_clause_frame` read a slot. Each now reads it as the variable the frame holds;
   the clause loads, and `Fwd16[Int64].go(?t, 5)` answers "one", `Fwd16[Tag].go(?t, tag(1))`
   "tag". Back-out [FS]: `a_citation_at_the_type_is_refused_where_the_clause_relies_on_it`
   fails, its base not loading.
3. **Reliance was not carried through such a slot** (`route_typer_only_reliance`). Once
   finding 2 loaded the clause, `Fwd16[Marker[Int64]].go(?t, ?)` loaded and would answer every
   row of `vals`: what the goal fixes came back as a slot, which `own_sort_params_in` reads as
   naming nothing. The routing opens the caller's frame first (`frame_slots_opened`); refused
   now. Back-out [FR]: the same row fails, at that case alone.
4. `candidates_at`'s doc had moved onto `is_membership_spec`: moved back.
5. `note_typer_only_call` returned `Ok` where the callee had no signature; both callers typed
   the call against it, so it is a panic now (the root CLAUDE.md, "a loud error over a silent
   skip").
6. `call_refusal` named the callee as a sort parameter's owner where it found no parent sort; it
   names the sort that declares the parameter (`declaring_scope_symbol`), with no fallback.

Not changed: the `expect` in `typer_only_at_some_type` (a variable of some type the clause does
not write). No program was found that reaches it, and a panic is the loud form.

## S3b.6b++ — the gate (2026-12-15)

After the review's fixes, with no switch in the source:

- `scripts/test.sh`, the whole workspace (optimized, shared base): 13 576 passed, 0 failed.
- `scripts/families.sh`: every family passed, no verdict moved.
- `ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p anthill-core`: 12 481
  passed, 0 failed (`load recipe OBSERVED … TWO-STEP`).

## S3b.6b++ — the spec text (2026-12-15)

Put to the user one change at a time, in the order of "The spec text the step owes" above.

- Change 1 (§5.3, the sort with no constructors and no operation). The user could not read
  "checked by the typer alone" ("What mean 'the typer checks on its own'?!!!"), nor "That means
  none in its body, none in a secondary entry, and none in a sort it requires" (a sentence 6b's
  text already had). Decided: "Say only at load": such a sort is "checked only at load", and
  "when the program runs, nothing checks a value of it". The second sentence is put again in
  plain words: where an operation counts — the sort's body, a block that adds to the sort
  (`namespace Base … end`), a sort it requires — each measured to make `Base` a spec, where
  `rule b(?x: Base) :- true` is refused at load ("a sort with a dictionary and no parameter").
- Change 1 applied (user: "Yes, drop it"): the sentence on where an operation is written was
  dropped — the user: "you say sort without operations, and then say when this operations
  (which absent) can't be" —, and the paragraph opens "A sort with no constructors and no
  operations is checked only at load". An operation of a block that adds to the sort, or of a
  sort it requires, is the sort's operation, so "no operations" says it.

## S3b.6b++ — a rule counts as an operation (2026-12-15)

Raised by the user on change 1's line "It may declare rule members, if it has no type parameter":
"Why it may declare rule members, if it has no type parameters?! All rules are operations, which
returns Relation". Why the code did so: a sort's class (`typing::sort_class`) reads its
`operation`s alone, so a rule passed as no operation; 6b declined the whole-type test to a sort
with type parameters and a rule member, to keep `SortDomain[T]` (whose `fill` and `check` are
rules) from being taken for a marker, and left a sort with rules and no type parameter at the test
it had. Decided: "Yes, count rules"; "if we have some rules, what means having operations/rules
it should not depend from type parameters".

- Built: `typing::chain_declares_a_rule` (beside `chain_declares_an_operation`), read in
  `fill_derive::why_no_outer_type_test` in place of 6b's condition. A sort with no constructors
  that declares a rule — declared (`rule pick(?x)`) or with clauses, in its body or a block that
  adds to it, or in a sort it requires — has no domain, with or without type parameters. A later
  load that adds a rule to a sort checked only at load is refused by the same rule
  (`refuse_outer_type_tests_given_an_operation`). The sort's class is not changed: it still reads
  `operation`s alone.
- MEASURED, the first version counted every relation of the sort's scope: a provision block's
  rule too (`provides SortDomain[T = Shape] where rule fill(circle(r: 1)) :- true end`, held as
  `fill#SortDomain`), so `Shape`'s written domain was declined and
  `wi_v69ps_s3b3_typechecked_arguments_test`'s two rows at it answered `circle(r: 2)`. A block's rule is
  the provision's (`KnowledgeBase::is_block_rule`), and is not counted.
- The library: `anthill.logic.Classical` and `anthill.logic.Constructive` (no constructors, no
  type parameters, rules only) had the test at load alone; they have no domain now. Nothing in the
  suite cites one. The stdlib loads; `Marker`, `Base` keep theirs (probes on the debug CLI).
- `anthill-core` (optimized), with the first version: 3 failed — the two `Shape` rows and 6b's
  `a_spec_with_rule_members_and_no_type_parameter_is_checked_by_the_typer`, which pinned the old
  rule. That row is replaced by `a_sort_with_a_rule_is_a_spec_whatever_its_parameters` (a rule
  declared, with clauses, added by a block, of a required sort; the control `Base2`, `Base3`; a
  later rule refused).
- Back-outs (selection `wi_v69ps wi_dapcn_s35d wi_8dxvk_rule_requirements`, 133 rows, all passing
  with no switch): [RU] a rule not counted fails the new row and `a_spec_with_rule_members_is_no_marker`
  (the type-parameter case is the same count now); [BR] a block's rule counted fails the two
  `Shape` rows.
- Spec text for the rule count, applied (user: "Apply as shown"): change 1's line "It may declare
  rule members, if it has no type parameter" deleted; "A sort with type parameters and a rule
  member is a spec too" replaced by "A sort with a rule is a spec too, with or without type
  parameters. A rule is an operation, one that returns a `Relation`."
- Gate after the rule count: `scripts/test.sh` 13 576 passed, 0 failed; `scripts/families.sh`
  passed, no verdict moved; `ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p
  anthill-core` 12 481 passed, 0 failed (recipe TWO-STEP observed).

## S3b.6b++ — a marker part inside a function type, measured (2026-12-15)

Found measuring change 2 of the spec text (the function-type paragraph). A marker's provider has
no condition since the typer-only rule, so the type the whole-type test reads off a function
type's provider holds the marker part as the bare sort (`resolve::provider_type`, "a whole-type
test around it tests nothing there"). The readers disagree on what the bare sort means, and the
typer does not make up for it at load. Program (`ask.anthill`, scratchpad `spec2/`):

```anthill
sort Marker[T] end
sort Wrap
  sort T = ?
  entity w
  rule el(?x: T) :- true
end
operation mi(m: Marker[T = Int64]) -> Int64 = 1
operation ms(m: Marker[T = String]) -> Int64 = 2
rule col(?f: (Marker[T = Int64]) -> Int64) :- true
rule direct() :- col(ms)
rule chkMs() :- SortDomain[T = (Marker[T = Int64]) -> Int64].check(ms)
rule elMi() :- Wrap[T = (Marker[T = Int64]) -> Int64].el(mi)
```

| query | 6b+ (ff221671e) | 6b++ (working tree) |
|---|---|---|
| `direct()` | no solutions | holds (wrong) |
| `chkMs()` | no solutions | holds (wrong) |
| `elMi()` | holds | no solutions (wrong) |

Both versions load the program. Over `fact named("mi", mi)`, `fact named("ms", ms)`:
`SortDomain[…].check(?f)` answers `mi` at 6b+ and `mi`, `ms` now; `Wrap[…].el(?f)` answers `mi`
at 6b+ and nothing now; a column `colM(?t, ?f: (Marker[T = Int64]) -> Int64) :- named(?t, ?f)`
answers `mi` in both (its argument unbound: the guard and the `fill`). No test pins any of it: the
provider-chain tests were moved off markers in this step.

The typer at load, the same in both versions: a rule clause does not compare an operation's
reference with a column's function type. `rule col2(?f: (Int64) -> Int64) :- true` with
`col2(fs)`, `fs: (String) -> Int64`, loads and fails when run; so do a field (`h(f: fs)` at
`(Int64) -> Int64`) and `?g <=> fs, col2(?g)`. An operation body compares: `useF(fs)` is refused,
"expected Int64 -> Int64, got String -> Int64", and `useM(ms)` "expected Marker[T = Int64] ->
Int64, got Marker[T = String] -> Int64". The flow judge does not look inside a function type
(`typer_only_part`), on the reading that the whole-type test compares the whole type there, which
the bare sort makes untrue.

Also found, the same in both versions: `SortDomain[T = Tag].check(tag(n: 1))`, with `Tag`
requiring a marker, is refused at load, "no provider answers `Marker[T = Int64]`"; a column at
`Tag` loads and answers.

## S3b.6b++ — check at load, built (2026-12-15)

Decided with the user (2026-12-15), "Check at load", on the program above:

- A rule clause compares an operation's reference with its position, as an operation body
  already does. `direct()` (`col(ms)`) and `col2(fs)` are refused at load.
- A function value of some type, at a function type with a marker part, is refused at load.
- When the program runs, a marker part accepts any parameter in every test, so `elMi()` answers.

### What was built

- **The run time (part A).** A clause's type variable whose provider is a marker's now reads the
  bare sort, as the whole-type test does (`fact_goals::DictionaryReading::Carrier`). It read
  `Marker[T = ?t]` before, and the conform refused `mi` against `Function[A = Marker[T = ?t], …]`:
  the heads differ, and the fall-back binds no variable at an invariant parameter. A fact's key
  keeps the wildcard.
- **The rule typer meets a reference with its position (part B).** An operation with parameters,
  named without parentheses, is its function value in a rule clause, typed as an operation body
  types the reference (`rule_constraints::operation_reference_type`). It is met with its position
  as a lambda is (`LatePosition::LambdaArg`): at a column, a construction's field, a list's
  element, an equality's side, `SortDomain[T = …].check` and `.fill`. At a position that is no
  function type it is met as any value of its type is (`col3(fi)` at `Int64`).
- **A nullary name is its call in a rule body**, as the run time reads it: `?x <=> seven` answers
  7. So part B takes only an operation with parameters (`names_a_function_value`).
- **A fact's operation is typed (part B).** `fact one("a", fi)` gives `one`'s second column
  `(Int64) -> Int64` (`relation::clause_goal_columns`, `fact_function_value_type`). Before, the
  column had no type, and no flow to a marker part was ever "of some type" over a fact.
- **A marker part inside a function type (part C).** The test of a function type reads a marker's
  name and not its parameters there. So `typer_only_part_at` reads a type at a depth
  (`TestDepth`): at a value's type every part checked only at load counts; inside a function type,
  only one with type parameters does. `Base` in `(Base) -> Int64` is told apart by its name. The
  reliance of a clause and of an operation on a parameter carries the depth it was read at, so a
  citation and a call are judged at it.
- **A lambda's misfit at a field or an element is refused.** Found by these measurements:
  `colL([lambda (x: String) -> 2])` at `List[T = (Int64) -> Int64]` loaded, at 6b+ too, its
  misfit dropped (`settle_lambda_arg`).
- **The refusals say "checked only at load"** ("Say only at load", 2026-12-15), and say what the
  test does at the part: "when the program runs, no test reads a value there", or, inside a
  function type, "the test of a function type reads its name there, and not its parameters".

### Measured, 6b+ (ff221671e) against the working tree, debug CLI

Part B, over `col2(?f: (Int64) -> Int64)`, `col2e(?f: (Int64) -> Int64 @ {Error})`, `col3(?x:
Int64)`, `colL(?l: List[T = (Int64) -> Int64])`, `fs: (String) -> Int64`, `fi: (Int64) ->
Int64`, `boom` raising `Error`:

| clause | 6b+ | now |
|---|---|---|
| `?g <=> ms, col(?g)` | no solutions | refused |
| `?g <=> fs, col2(?g)` | no solutions | refused |
| `?l <=> [fs], colL(?l)` | no solutions | refused |
| `colL([fs])` | no solutions | refused |
| `?x <=> h(f: fs)` | no solutions | refused |
| `col2(boom)` | no solutions | refused, "expected Int64 -> Int64 @ {}, got Int64 -> Int64 @ {Error}" |
| `col2(S.inS)` | no solutions | refused |
| `SortDomain[T = (Int64) -> Int64].check(fs)`, `Wrap[…].el(fs)`, `.fill(ms)` at a marker | no solutions | refused |
| `col3(fi)`, `SortDomain[T = Int64].check(fi)` | no solutions | refused, "expected Int64, got Int64 -> Int64" |
| `colL([lambda (x: String) -> 2])` | no solutions | refused |
| `col3(lambda (x: Int64) -> x)` | no solutions | refused, "expected Int64, got Int64 -> Int64" (found by the review) |
| `col2e(fi)`, `col2e(boom)`, `col2(fi)`, `check(fi)`, `el(fi)` | holds | holds |
| `col0(seven)` | refused | refused (the same message) |
| `col3(seven)`, `?f <=> seven` | holds, 7 | holds, 7 |
| `fact one("a", fi)` with `?f <=> 5` | no solutions | refused, "expected Int64 -> Int64, got Int64" |
| `not(col2(fs))`, `(col2(fs) \| true)` | holds | holds: nothing is refused in a scope (S3.5c) |

Part C, over `named("mi", mi)`, `named("ms", ms)`, `named("fb", fb)` and `Fwd[A]`'s `go(?t) :-
named(?t, ?f), Wrap[T = (A) -> Int64].el(?f)` (`Fwd2[B]` cites `Fwd[A = List[T = B]]`, `Fwd3[C]`
reads at `C`):

| clause | 6b+ | now |
|---|---|---|
| `named(?t, ?f)`, then `check(?f)`, a bound, or `el(?f)` at `(Marker[T = Int64]) -> Int64` | "mi" | refused |
| the same at `(Base) -> Int64` | "fb" | "fb" |
| `Fwd[A = Marker[T = Int64]].go` | "mi" | refused |
| `Fwd[A = Base].go` | "fb" | "fb" |
| `Fwd2[B = Marker[T = Int64]].go2` | no solutions | refused |
| `Fwd3[C = (Marker[T = Int64]) -> Int64].go3` | "mi" | refused |
| `Fwd3[C = (Base) -> Int64].go3` | "fb" | "fb" |
| `Fwd3[C = Base].go3` | no solutions | refused (the earlier rule of 6b++) |
| `cnt[X = Marker[T = Int64]]()`, `cntC[X = (Marker[T = Int64]) -> Int64]()` | refused (no provider chain at 6b+) | refused |
| `cnt[X = Base]()`, `cntC[X = (Base) -> Int64]()` | refused (no provider chain at 6b+) | 1 |
| `Wrap[T = (Marker[T = Int64]) -> Int64].el(mi)`, `check(mi)` | holds | holds |

At 6b+ the marker's whole-type test told `mi` from `ms` at run time; since 6b++ nothing does, and
the load refuses a value of some type there.

### The suite

An optimized `anthill-core` run before the rows moved one test:
`wi_7exey_sort_operation_face_test::the_type_as_data_is_the_face_and_prints_with_the_bracket`.
Its `rule byBare(1) :- held(Positive)` puts the operation `Positive`, `Int64 -> Bool`, at a
column of `Type`. It loaded and found nothing; it is refused now, "expected Type, got Int64 ->
Bool". The row asserts the refusal, its other back-out ("bare is the type") unchanged.

### Back-outs (MEASURED 2026-12-15)

The rows are `wi_v69ps_s3b6pp_check_at_load_test`. One build, a switch per part, removed after.
Each row reports every case that does not hold, so a switch shows each case it moves.

| switch | what it backs out | fails |
|---|---|---|
| [RB] | a reference read as before, untyped (`names_a_function_value` false, a bare `Ref` no reference) | 11 of 12 cases of the misfit row (all but the lambda), the two no-function references |
| [RN] | a function value at a position that is no function type not met | all three no-function cases (the lambda's measured after the review) |
| [RL] | a lambda's misfit at a field or an element dropped | the lambda case |
| [R0] | a nullary name read as its function value | all three nullary cases: `?x <=> seven` answers `seven`, `col3(seven)` refused, `col0(seven)` loads |
| [RF] | a fact's operation untyped | both refused fact clauses, all ten marker-part cases, `Fwd3[Base].go3` (they load) |
| [RA] | the carrier reading of a marker's provider as `Marker[T = ?t]` | `Wrap[…].el(mi)` answers nothing; `check(mi)` and `colM(mi)` answer |
| [RC] | no part read inside a function type | all ten marker-part cases load |
| [RD] | a function type's parts read as a value's | the six `Base` cases refused; the ten marker-part cases refused in a value's words |

The control row (a reference of its type holds) passes under every switch.

### Open points

- `col0(seven)` is refused with "seven.return (op-return): expected Int64, got () -> Int64": the
  words of the call's return, not of the column. The same at 6b+.
- A fact that holds an operation with no body keeps an open column
  (`fact_function_value_type` gives `None`; the typer makes no reference of such an operation).
- A generic operation's reference at a column, `col2(idp)`, answers with a residual
  `apply_check(…)`, at 6b+ too.
- A dotted reference at a goal's argument: the typer reads `S.inS0` as the operation's function
  value (WI-20261030-4BXDW), but the run time passes the term `field_access(S, inS0)`. So
  `col2(S.inS0)` loads and answers nothing, at 6b+ too; `?f <=> S.inS0, col2(?f)` answers. Not
  in the rows' controls.
- `SortDomain[T = Tag].check(tag(n: 1))`, with `Tag` requiring a marker, is refused at load (above).

### The review (/code-review high, 2026-12-15)

Six findings. Fixed: a lambda at a position that is no function type loaded
(`col3(lambda (x: Int64) -> x)`), where the reference is now refused; `settle_lambda_arg` meets
both alike. Its row case and back-out are above. Not fixed, each recorded:

- The words at `TestDepth::WholeType` name a function type. The depth is also entered inside an
  effect's parameters outside any function type, where the words do not fit. No row reaches it.
- A fact holding a body-less operation keeps an open column (open points, above).
- Pre-existing, at 6b+ too: the dotted reference at a goal's argument, `col0(seven)`'s words, and
  `col2(idp)`'s residual (open points, above).

The `anthill-core` suite, optimized, passed before the review's fix.

### The gate (2026-12-15)

After the review's fix: the full `scripts/test.sh` passed, 13 584 tests in 36 binaries, none
failed; `scripts/families.sh` passed, no verdict moved; `ANTHILL_TEST_OPT=2
ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p anthill-core` passed, 10 817 tests.

### The spec text, change 2 (applied 2026-12-15, "Apply as shown")

kernel-language §5.3, the paragraph on a function type's test. "Tested the same way" was 6b's
words, when a marker's test read its type; it now says the test runs when the program runs. The
example of a type whose parameter has no `TypeValue` moved from `Marker[T = Term]`, which no
longer has a test, to `(Term) -> Int64` (measured: `c(?f)` at it leaves `domain(?_, (Term) ->
Int64)`). A new paragraph says what "Check at load" decided: inside a function type the test reads
a marker's name; the load tells `mi` from `ms`; a value of some type there is refused at load; a
sort with no type parameters is told apart by its name. Each sentence measured on the CLI
(`colM(mi)` holds, `colM(ms)` and `named(?t, ?f), colM(?f)` are refused, `named(?t, ?f),
colB(?f)` answers `"fb"` alone).

### The spec text, change 3 (applied 2026-12-15, "Apply as shown")

Five sentences that still described a run-time test for a sort checked only at load:

1. The `check` of a sort with no constructors was "the conformance check its `fill` is"; it holds
   of any value now.
2. The kernel's `domain` test is built into the `fill` of an infinite primitive alone
   (`derive_outer_type_test` is called only from the primitives' loop), no longer a sort's with
   no constructors.
3. The later-load refusal is of a sort checked only at load, not "a sort with either test".
4. `Marker[T = Term]` has a domain now, with no condition (measured: `anyTM(?m)` answers once,
   unconditional; `SortDomain[T = Marker[T = Term]].check(?m)` holds); `(Term) -> Int64` stays the
   example of a type with none.
5. The `SortDomain` a rule takes with no line written: the example is `Option[T = A]`, whose
   provider is built from `A`'s; a marker's provider needs nothing from `A`.

## S3b.6b++ — a nullary name passes its function value (2026-12-16)

Decided with the user (2026-12-16), "Pass the function", to the question: should `col0(seven)`,
at a `() -> Int64` rule column, pass the function, as §5.4 says? A nullary operation's name is its
call, except where it stands at a function type its result does not fit. There it is the function
value: "an arrow-typed slot lifts, everything else calls". An operation body read it so already;
a rule body and a query now read it so too.

### What was built

- **The clause's typing decides (`rule_constraints::nullary_function_value_at`).** At a column, a
  construction's field, a collection's element and `SortDomain[T = …].check`, a nullary name is
  its function value where the position's type, as the clause has typed it so far, is a function
  type its result does not fit. The operation must have a body to run, as in an operation body.
  The typing records the name (`LiftedName`), and a copy of the typing (a scope, a cycle goal, a
  query) passes its names out to the clause.
- **The stored goals hold the value (`goals_with_function_values`).** Each recorded name is typed
  at its position as an operation body types it there (`type_check_node`, `member_as_function`):
  a reference marked `CallClass::EtaOpRef`, with its dictionary, the labels of the position's
  parameters and its type. It replaces the name in the rule's stored body, before the dispatch
  walk, and in a query's goals.
- **The resolver evaluates the reference where it stands (`evaluated_form`).** A reference marked
  as a function value is evaluated to the value, as the operation body's evaluator does. So
  `keep0(seven, ?f)` binds `?f` to `OpRef[op = seven, spreadLabels = TupleLiteral]`, the value
  `getThunk() = seven` returns.
- **A function value stays one when written back into a goal (`value_as_occurrence`).** The view
  of an `OpRef` is data that names its operation, and nothing turned it back into a value the
  evaluator applies. It is spliced whole now. This also fixes two failures that predate the step
  (table below).

### Measured, 6b+ (ff221671e) against the working tree, debug CLI

Over `col0(?f: () -> Int64)`, `keep0(?f: () -> Int64, ?f)`, `colS0(?f: () -> String)`,
`colL0(?l: List[() -> Int64])`, `keepL`, `h0(f: () -> Int64)`, `runThunk(f) = f()`, `runH`,
`runFirst` (applies a list's head), `getThunk() = seven`, `S.inS0() = 5`:

| clause | 6b+ | now |
|---|---|---|
| `col0(seven)` | refused, "seven.return (op-return): expected Int64, got () -> Int64" | holds |
| `keep0(seven, ?f), ?r <=> runThunk(?f)` | refused | 7 |
| `?h <=> h0(f: seven), ?r <=> runH(?h)` | refused | 7 |
| `colL0([seven])` | refused | holds |
| `keepL([seven], ?l), ?r <=> runFirst(?l)` | refused | 7 |
| `SortDomain[T = () -> Int64].check(seven)` | no solutions | holds |
| `col0(S.inS0)`, `keep0(S.inS0, ?f), ?r <=> runThunk(?f)` | refused | holds, 5 |
| `keep0(seven, ?f), ?f <=> getThunk()` | refused | holds |
| `not(not(col0(seven)))`, a disjunction of `keep0(seven, ?f)`, a cycle goal `cyc2(seven, 0, ?r)` | no solutions, no solutions (a scope is refused nothing), refused (measured under [PT]) | holds, 7, 7 |
| query `col0(seven)`, `keep0(seven, ?f)` | refused | holds |
| `colS0(seven)` at `() -> String` | refused, "seven.return (op-return): expected Int64, got () -> String" | refused, "colS0._1 (rule-column): expected () -> String, got () -> Int64" |
| `SortDomain[T = (Int64) -> Int64].check(seven)` | no solutions | refused, "check._1 (rule-column): expected Int64 -> Int64, got () -> Int64" |
| `?x <=> seven`, `col3(seven)`, `?r <=> runThunk(seven)` | 7, holds, 7 | 7, holds, 7 |
| `col0(Zeroable.zero)`, a spec member with no body | refused | refused (the same) |
| `?l <=> [seven], colL0(?l)` | refused | refused (the same): the element's type is fixed by a later goal |
| `colO(nothing)`, `nothing[T]() -> Option[T]` at `() -> Option[T = Int64]` | refused | conditional: the column's `check` waits on a generic operation's reference (6a) |

Two failures from before the step, fixed by the spliced `OpRef`:

| clause | 6b+ | now |
|---|---|---|
| `keepL(getL(), ?l), ?r <=> runFirst(?l)`, `getL() = [seven]` | residual, "unknown operation: h" | 7 |
| `colR(getThunk(), ?r)`, `colR(?f, ?r) :- ?r <=> runThunk(?f)` | residual, "unknown operation: runThunk.f" | 7 |

### Back-outs (MEASURED 2026-12-16)

The rows are in `wi_v69ps_s3b6pp_check_at_load_test`: the function value at a function type (nine
cases), in a scope and a cycle (three), in a query and after a later load (three), a function value
of another function type (two), and the control, the name as its call (five). One build, a switch
per part, removed after.

| switch | what it backs out | fails |
|---|---|---|
| [PT] | the typer reads the name as its call at a function type too | every function-value case is refused, `check(seven)` answers nothing; both cases of another function type move back to 6b+ |
| [PW] | the clause keeps the name as written | the field is refused; every other function-value case answers nothing |
| [PE] | the resolver does not evaluate the reference | `?f <=> getThunk()` answers nothing: `?f` holds the reference as written |
| [PS] | a function value written back into a goal as its view | seven function-value cases, the three query and later-load cases, and `runThunk(seven)` in the control |
| [PL] | the names a scope's or a cycle goal's copy reads not passed out | `not(not(…))` and the disjunction answer nothing |
| [R0] | (6b++'s earlier switch) a nullary name read as its function value everywhere | every function-value case; in the control `?x <=> seven` answers the function value, `col3(seven)` is refused, `col0(Zeroable.zero)` loads |

A stamp of the value's type, written by hand at first, was measured unneeded (`type_check_node`
stamps it) and removed. A rule that the argument evaluation not descend into an `OpRef` was
measured unneeded once the `OpRef` is spliced, and removed.

### Open points

- The order: the name is read at the type its position has where the clause reaches it. `?l <=>
  [seven], colL0(?l)` is refused, the element's type fixed only by the later goal.
- A generic nullary operation's function value answers conditionally (above).
- A spec member named on a type bracket, `Zeroed[T = Int64].zero`, is read without the receiver's
  instance, and stays its call at `() -> Int64`: refused, at an operation's parameter too, at 6b+
  too. The operation body reads it at the receiver (`nullary_member_is_function_value`).
- A name with parameters (`fi`) passes as the bare name: it applies, and is not equal to the
  `OpRef` an operation returns (`keep1(fi, ?f), ?f <=> getFi()` answers nothing). A dotted one
  (`S.inS1`) answers nothing at a column. Both at 6b+ too.
- At a column the clause infers, `cyc3(?f, …) :- …, ?r <=> runThunk(?f)`, a citer does not read a
  function type, and `cyc3(seven, 0, ?r)` passes 7, with a residual. At 6b+ too.
- A dotted name in a query answers nothing, as every qualified name in a query does (at 6b+ too).

### The review (/code-review high, 2026-12-16)

Eight findings. Fixed: the typer-fault errors named a rule "function value", now the operation
(`OperationAsFunctionValue`); two doc comments in `evaluate.rs`; no row drove the scope and cycle
plumbing, now the row above with [PL]. Not fixed, each recorded:

- `evaluated_form` evaluates every reference marked as a function value, also one the dispatch
  walk made inside a call's argument. A reference reading an enclosing requirement could find no
  frame. Probed: a spec member as a function value in a rule body is refused at load, at 6b+ too,
  before the run time. The gate runs every other.
- The spliced `OpRef` reaches every caller of `value_as_occurrence`, the typer's too. Left to the
  gate.
- The generic operation's conditional answer, the receiver-bracketed member, and a dotted name in
  a query: open points, above.

### The gate, first run (2026-12-16)

Three tests failed, the same three on the full run and on the two-step load:

- `wi_6q43w_nullary_operation_name_test::a_nullary_name_at_a_query_function_parameter_is_the_function`
  and `wi_4bxdw_dotted_operation_name_test::a_dotted_operation_name_in_a_query_is_the_function`: the
  query `applyThunk(seven, ?r)` was refused, "a typer fault". The query converter makes a name at
  an operation's function parameter the name itself, an `Expr::Ref` the call applies
  (`load::query_function_value_arguments`, WI-20261023-6Q43W). The lift read that `Ref` as a call
  and recorded it, and typing it gave the `Ref` back. Fixed: a `Ref` and a reference already
  marked are not lifted (`nullary_function_value_at`). Both tests pass, and the query answers 7,
  as at 6b+.
- `wi_6q43w_nullary_operation_name_test::a_relation_column_reads_the_call`: a control pinning the
  refusal this step removes. Over `relHolds(?f, ?r) :- applyThunk(?f, ?r)`, whose column the clause
  types at `() -> Int64`, `relHolds(seven, ?r)` was refused, "seven.return (op-return): expected
  Int64, got () -> Int64", in a rule body and in a query. Now both answer 7. The test is
  `a_relation_column_passes_the_function` now, and drives both. It fails under [PT], the clause
  refused at load again.

### The gate, second run (2026-12-16)

After the fix: the full `scripts/test.sh` passed, 13 588 tests in 36 binaries, none failed;
`scripts/families.sh` passed, no verdict moved; `ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1
scripts/test.sh -p anthill-core` passed, 12 493 tests in 13 binaries, none failed. The build's one
warning, an unread assignment in `load.rs`'s `mark!` timing macro, is in code this step does not
touch and is there at 6b+ too.

### The gate, after the rebase (2026-12-16)

The push was refused: `origin/main` had 15 commits from another session (WI-20261215-7G384,
WI-20261215-AEZR4, WI-20260929-05ZQE, WI-20261214-GHR23, WI-20260930-K5KQ9), changing 13 of the
files this step changes. 6b+ and 6b++ were rebased onto `1c565dd38` with no conflict, and the gate
ran again on the combined code: `scripts/test.sh` 13 639 passed, 0 failed, 26 ignored, in 36
binaries; `scripts/families.sh` passed, no verdict moved; the two-step load 12 544 passed, 0
failed, 9 ignored, in 13 binaries.

### The spec text (2026-12-16)

kernel-language §5.4, after "an arrow-typed slot lifts, everything else calls": a slot is also a
rule's column, an entity's field or a list's element; at a function type the operation's result
does not fit, the name is the function, with `seven`, `runThunk` and `keep0` declared in the
example; a query follows the same rule; and the slot's type is the one the clause has given it
where the name is written, so `?l <=> [seven], colL0(?l)` is refused. Decided with the user
(2026-12-16): "Apply as shown", after the questions on what `seven` is ("Show me the full
program") and on the first wording, "A query reads a name so too" ("How can query read a
name?"), which the text no longer uses. The program shown, measured on this tree and on 6b+, is
the before/after table above (`atColumn`, `passed`, `inField`, `inList`, `called`, the queries
`keep0(seven, ?f)` and `col0(seven)`, and `later`, refused).

## The next step: `TypeValue` made from the type, with one search — measured (2026-12-16)

Decided with the user (2026-12-15), "Next step, with search": `TypeValue` is made from the type
where a call needs it, with no `provides TypeValue` fact stored per sort, and one search is
turned on. Started 2026-12-16 ("Start the next step") on `1ae906acf`.

- **The patch re-applied.** `docs/measurements/077-s3b/one-search.patch` applies to `1ae906acf`
  (one hunk moved by 6 lines). Its predicate keeps the back-out switch `ANTHILL_BACKOUT_ONE_SEARCH`.
- **The whole workspace with one search** (`scripts/test.sh`): 13 598 passed, 41 failed, 26
  ignored. By cause:
  - A sort that a `provides` names has no `TypeValue` (36): `wi_9wvt7_error_reify` 20,
    `wi_bdvyw_boundary_pattern` 7, `wi_rdns4_shared_row_tail` 3 (rows the other session added
    since the 2026-12-15 count, at `Shape` with `Circle provides Shape`),
    `error_row_admits_what_a_boundary_catches` 2, `wi_atvc1` 2, `wi_9wvt7_review7` 1,
    `typing_test` 1.
  - `TypeValue` answers a required sort's (3): `wi_sqzpq_type_pattern` 3.
  - `requires Sp[A]` over a sort with no type parameter (1): `wi_m32c2`.
  - A `SortDomain` that needs a provider of what its sort requires (1): `wi_v69ps_s3b6b`'s
    `a_sort_with_a_rule_is_a_spec_whatever_its_parameters`, a test written after the patch.
- **Why `TypeValue` answers another sort's.** The stored fact of a sort carries the sort's own
  `requires` before its parameters' evidence (`provider_dict_chain`; the reader skips them,
  `type_of_type_value_dictionary`). Under one search a `requires` of a sort nothing provides
  fails, the sort's fact with it, and the search answers with the required sort's fact. Measured,
  the exception (`ANTHILL_BACKOUT_ONE_SEARCH=1`) against one search, then one search with
  `sort Base2Provider { provides Base2 }` added:

  | call | the exception | one search | one search, `Base2` provided |
  |---|---|---|---|
  | `type_value[T = Cat]()`, `Cat requires Animal` | `Cat` | `Animal` | — |
  | `type_value[T = Base3]()`, `Base3 requires Base2` | `Base3` | `Base2` | `Base3` |
  | `type_value[T = BT2]()`, `BT2 requires Base3` | `BT2` | `Base2` | `Base3` |
  | `SortDomain[T = Base3].check(bt2(n: 1))` | holds | refused, "no impl provides b.Base2" | holds |

  Each wrong answer is silent. Built from the type, as a tuple's (`synth::tuple_instance`) and an
  effect row's (`row_type_value_instance`) are, none can happen: the instance names the type it
  is built from and needs nothing its sort requires.
- **`Sp[A]` names its carrier.** (Corrected the same day: this note first read the bracket as
  binding nothing, and planned to refuse it.) On a spec with no type parameters, a positional in
  a `requires` or `provides` clause is the provider's carrier, legal since WI-407
  (`NonMonotonicStore[FileStore]`; `kb/mod.rs`'s `excess_positional`, `load.rs`'s
  `name_goal_positionals`). So `requires Sp[A]` asks for `A`'s provider of `Sp`. In a type the
  same bracket is refused, `x: Sp[Int64]`: "`m.Sp` is over-applied … it declares no type
  parameters" (kernel-language §5.4). Measured over `sort Sp { operation size(s: Sp) -> Int64 }`
  with `Car` and `Van` providing it: `wi_m32c2`'s `req[A](a: A, xs: List[T = Sp]) requires
  Sp[A]`, called as `req(car(n: 1), [car(n: 1), van(n: 2)])`, is refused under one search,
  "constructing `Sp` is ambiguous among providers: Car, Van": the search does not read the
  carrier `A = Car`. With the exception it was never searched. Inside the body,
  `req[A](a: A) requires Sp[A] = Sp.size(a)` is refused either way at `Sp.size(a)`, "expected
  Sp, got ?A".
- **The plan.**
  1. A goal `TypeValue[T = τ]` whose type is a sort, bare or applied, is answered by an instance
     built from `τ` (`synth`, beside `tuple_instance`): the sort, and one sub-instance per type
     parameter in declaration order — at what `τ` binds there, or the unwritten parameter's
     evidence (`unwritten_parameter_of_a_type`). Nothing the sort requires. A type parameter of
     the caller is answered by its requirement, as now.
  2. The loader stores no `provides TypeValue` fact: `type_value_derive::run` keeps its refusal of
     a written one, and `derived_type_value_carriers` goes. `SortProvidesInfo` no longer lists
     `TypeValue` ("TypeValue is not a provision", 2026-12-15).
  3. The reader `type_of_type_value_dictionary` reads the parameters' evidence from the first sub.
  4. One search, the patch's predicate, without its switch.
  5. A requirement's carrier (`Sp[A]`) chooses the provider at the call: at `A = Car`, `Car`'s.
  6. The fixtures: `wi_v69ps_s3b6b`'s `Base2` gets a provider ("Add a provider", 2026-12-15);
     `wi_m32c2`'s `req` is answered by `Car`'s provider (item 5).
  7. The spec text: §5.4 ("Every `TypeValue` instance is derived") and §8.2 (a requirement of a
     sort whose chain declares no operation "passes nothing at run time").
- **Open, to ask:** whether `SortDomain`'s providers, written per sort when the sort loads
  (`sort_domain_derive`, `fill_derive`), are made at the call too, in this step.

### `SortDomain` made at the call, a written one first — analysis (2026-12-16)

Asked by the user (2026-12-16): "Analise, is this possible. We can make custom SortDomain be a
first priority. In general, as with any search, we have back-search when nothing is found." The
search for `SortDomain[T = τ]` would be: the caller's own `requires SortDomain[T = X]`, as now;
then a domain written on the sort; then, when nothing written answers, a provider built from `τ`
at the call, holding the providers at its parameters, each found the same way.

- **A domain is written on its own sort only.** One written on another sort (a witness) is
  refused at load (077 S3.1, question 5; `wi_je2mt_provision_at_its_carrier_test`). So "written
  first" looks in one place, and a later load cannot give a library sort a domain.
- **Two of the three readers already build from the type.** The typed column
  (`typing::sort_domain_route`) and the run time (`KnowledgeBase::domain_evidence`) build the
  provider from the sort's one entry in `kb.sort_domains`, with no stored provider, and leave the
  slots of the sort's own `requires` empty. Only the provider search (`synth::resolve_inner`:
  `requires SortDomain[T = X]` at a call, `SortDomain[T = Hue].check(…)`, a rule's guard and its
  hidden column) reads the providers `sort_domain_derive::run` stores, which carry the sort's own
  `requires`. Measured over `sort Base2 end`, `sort Hue requires Base2 { entity hr; entity hg }`,
  nothing providing `Base2`:

  | program | the exception | one search |
  |---|---|---|
  | `rule colH(?x: Hue) :- true`, `colH(hr)` | 1 | 1 |
  | `SortDomain[T = Hue].check(hr)` | 1 | refused, "no provider answers h.Base2" |
  | `Driver.countAt[X = Hue]()` | 1 | refused, "a provision answers it, but `h.Base2` beneath it does not hold" |

  Built from the type, all three answer 1 with no provider of `Base2`.
- **Found means chosen.** The same `Hue` with `provides SortDomain[T = Hue] where rule fill(hr)
  :- true end` written on it: one search refuses `check` and `countAt` as above, the typed column
  answers `hr`. If the search went on past a written domain that fails, the derived one (`hr`,
  `hg`) would answer in its place, silently. Kept: a written domain that matches is the answer,
  and what fails beneath it is an error, as today.
- **A domain written for one type of a sort.** `sort Inside[T] { entity inside(v: T); provides
  SortDomain[T = Inside[T = Colour]] where rule fill(inside(v: red)) :- true end }` loads
  (`wi_hwd8a`'s control). The loader then derives nothing for `Inside`. Measured:

  | program | answer |
  |---|---|
  | `countAt[X = Inside[T = Colour]]()` | 1, the written domain |
  | `countAt[X = Inside[T = Bool]]()` | refused, "no impl provides SortDomain[T = i.Inside[T = Bool]]" |
  | `SortDomain[T = Inside[T = Bool]].check(inside(v: true))` | refused, the same |
  | `rule colIB(?x: Inside[T = Bool]) :- true`, `colIB(?x)` | no solutions |
  | `colIB(inside(v: true))` | no solutions |
  | the same over `sort Plain[T] { entity plain(v: T) }`: `colPB(?x)` | `plain(v: true)`, `plain(v: false)` |

  The typed column runs the domain written for `Inside[T = Colour]` at every `Inside`, and
  answers nothing at `Inside[T = Bool]`, silently, where the search refuses at load. A
  pre-existing fault.
- **A generic call at such a sort.** `operation viaGeneric[Y]() requires SortDomain[T = Y] =
  Driver.countAt[X = Inside[T = Y]]()` is refused at load today ("its carrier `i.Inside[T = Y]`
  holds `Y` … which declares no `requires` that covers it"). Over `Plain` the same pair answers 2
  called directly at `Plain[T = Colour]` and 2 through the generic operation at `Y = Colour`. If
  `Inside`'s other types took the derived domain, the search at `Inside[T = Y]` would find nothing
  written (a written `Inside[T = Colour]` does not match an unknown `Y`) and build the derived
  one: through the generic operation `Inside[T = Colour]` would count 2, called directly 1 — two
  domains for one type (predicted, not measured: that design is not built). Keeping one domain
  per type then needs the generic call refused wherever a written domain could match once `Y`
  is known.
- **What stays per sort.** `fill` and `check` are the sort's code, one clause per constructor,
  made once when the sort loads; they are the same at every type of the sort. What the call builds
  is the provider: which sort's code runs, holding the providers at its parameters.
- **Cost.** The stored providers of `SortDomain` and `Fillable` go; they cost about 5% of the
  stdlib's load (077 S1 (a)). Tests that list a sort's providers exactly list these two today.

**Decided with the user (2026-12-16): "One domain per sort".** `SortDomain` is made at the call
in the step after this one: the domain written on the sort first, and when the sort writes none, a
provider built from the type. A written domain that matches is chosen, and a failure beneath it is
an error. A sort writes its domain for its own type (`SortDomain[T = Inside[T = T]]`) or writes
none; one written for one type of the sort only is refused at load. `wi_hwd8a`'s control, which
loads `Inside[T = (Colour, Colour)]`, moves to refused then. This step keeps `TypeValue` alone.

### The step, built — `TypeValue` made from the type, measured (2026-12-16)

`synth::sort_type_value_instance` builds `TypeValue[T = τ]` where `τ` is a sort's type: the sort,
holding one sub-instance per type parameter in declaration order. Nothing the sort requires is in
it. Three gates read stored facts alone and refused a type with none. Each now reads the made
instance too:

- **The call's gate** (`dict::carrier_is_an_instance`): "is the carrier an instance of the spec
  by any route". It answered no for `Cat`, and the call was refused at load, "no row of
  `anthill.reflect.TypeValue` answers here". It now says yes for every sort but a type
  parameter (`type_value_made_from_the_type`).
- **The dispatch** (`carrier::resolve_at_goal`): a goal with no stored candidate was left to the
  run time, except a tuple's. The exception now holds for every instance the resolver builds
  (`synth::instance_built_by_the_resolver`: a tuple, a `TypeValue` at a sort or at an effect
  row). Before, the call loaded and died, "TypeValue.type_value: no dispatching dictionary".
- **The evaluator** (`Interpreter::expand_dispatching_dict`): it laid a dictionary out by the
  sort's `requires`, and refused `Cat`'s, "arity 0 but its requires chain wants 1". A `TypeValue`
  dictionary is now read as a tuple's: its member reads the subs off the dictionary itself.

The run time's constant evidence (`account_type_value_evidence`, the payload of a failed `match`)
is built the same way: a sort with no type parameter, whatever it requires. Two diagnostics that
said a spec has no `TypeValue` are gone (`instance_once_slots_known`,
`caller_writeable_application`); `NoInstance.failure` is no longer optional.

Measured, the `anthill` CLI, `docs/measurements/077-s3b/tv/`; the same answer under one search
and under the exception (`ANTHILL_BACKOUT_ONE_SEARCH=1`) unless shown:

| call | answer |
|---|---|
| `type_value[T = Cat]()`, `Cat requires Animal`, nothing provides `Animal` | `Cat` (one search, before: `Animal`) |
| `type_value[T = Base3]()`, `Base3 requires Base2` | `Base3` (before: `Base2`) |
| `type_value[T = BT2]()`, `BT2 requires Base3` | `BT2` (before: `Base2`) |
| `type_value[T = Shape]()`, `ShapeProvider provides Shape` | `Shape` |
| `type_value[T = Pair[A = Int64, B = Shape]]()` | `Pair[A = Int64, B = Shape]` |
| `type_value[T = Pair[A = Int64]]()` | `Pair[A = Int64]` |
| `type_value[T = Option]()` | `Option` |
| `type_value[T = Wrap[T = List[T = Option[T = Bool]]]]()` | the same type |
| `type_value[T = (Int64) -> Bool]()` | `Function[A = Int64, B = Bool, E = {}]` |
| `type_value[T = Nothing]()` | `Nothing` |
| `type_value[T = (Int64, Shape)]()` | `(Int64, Shape)` |
| `tvAt[P = Pair[A = Shape, B = Bool]]()`, `tvAt[P]() requires TypeValue[T = P]` over `Wrap[T = P]` | `Wrap[T = Pair[A = Shape, B = Bool]]` |

### A provider's own `requires` is read as a condition — measured (2026-12-16)

Asked by the user (2026-12-16): "So, it was require chain, but provider usually search nearest to
require chain? (As with operations wich can be overrided)"; then "with SortDomain - we have exactly
this require chain"; then "So, maybe fix bug in require chain".

The search is nearest first, as an override is. But it asks each provision's conditions before it
ranks them, and a provider's own `requires` is one of them (078 §2, WI-20261204-HHHCD). A
condition no provider answers takes the provision out, and the next one answers. `Cat`'s stored
`TypeValue` fact failed so, and `Animal`'s fact, which fits a goal at its sub-sort, answered. The
same happens with any spec (`docs/measurements/077-s3b/rc/`):

```anthill
namespace rc
  import anthill.prelude.{Int64}

  sort Desc
    sort T = ?
    operation tag() -> Int64
  end

  sort Animal end

  sort Cat
    requires Animal
    entity cat
    provides Desc[T = Cat]
    operation tag() -> Int64 = 2
  end

  sort AnimalDesc
    provides Desc[T = Animal]
    operation tag() -> Int64 = 1
  end

  operation go() -> Int64 = Desc[T = Cat].tag()
  operation tagAt[X]() -> Int64 requires Desc[T = X] = Desc[T = X].tag()
  operation goGeneric() -> Int64 = tagAt[X = Cat]()
end
```

| program | `go()`, `goGeneric()`: one search | the exception |
|---|---|---|
| as shown | 1, 1 | 2, 2 |
| `sort AnimalProvider provides Animal end` added | 2, 2 | 2, 2 |
| `Animal` declares `operation legs() -> Int64`, nothing provides it | 1, 1 | 1, 1 |

Each 1 is silent: `Cat`'s own provision is passed over for `AnimalDesc`'s. The last row is older
than this step: one search only adds a sort like `Animal`, which declares nothing. A call that
builds a `Cat` value is refused at load already: `Desc.describe(cat)` over `describe(x: T)` is
"requirement `rc.Animal` of `rc.Cat` cannot be supplied for the construction `rc.Cat.cat`". The
silent case is a call that builds none.

A `:-` condition is written to say "only where this holds", and taking the provision out there is
078 §2's rule. A provider's own `requires` that names none of its type parameters is the same at
every goal: where nothing provides it, the provision can never be used. Proposed to the user: a
sort with a constructor or a `provides` whose own such `requires` nothing provides is refused at
load ("`Cat` requires `Animal`, which nothing provides"); a `requires` over the sort's type
parameters stays a condition. Not yet decided.

### The step, the rest — measured (2026-12-16)

**Which sorts.** A `TypeValue` is made for a sort with a `SortInfo` fact
(`synth::type_value_is_made_for`): every declared sort, a spec among them. A type parameter has
none of its own (`T` of `Box[T]`, `B` of `tv[B]`); a requirement in scope supplies it. Nor has a
sort declared abstract at namespace level, `sort Term = ?` in `anthill.reflect`, which had no
stored fact either. A first cut asked "is it no type parameter"; it let `Term` in, and 13 tests
failed.

**Two readers asked the stored facts whether a spec is provided.** No `TypeValue` fact is stored,
so each read `TypeValue` as provided by nothing. Each now asks `synth::provided_by_every_sort`
first:

- `provides_index::spec_has_any_providers`, which decides whether a call at a type parameter no
  `requires` covers is refused. `operation tv[B](x: B) -> Type = TypeValue.type_value[T = B]()`
  loaded and died at the run, "no dispatching dictionary". It is refused again, as at
  `1ae906acf`: "expected `requires TypeValue[…]` covering abstract type parameter".
- `call_class::receiver_less_call_names_no_instance`, the bracket advice. `type_value()` with no
  bracket, under `requires TypeValue[T = A]` in a member of a sort, loaded. It is refused again:
  "Write the instance in the call's bracket: `anthill.reflect.TypeValue.type_value[T = A]()`".

**A failed part is named.** A `TypeValue` made from `Option[T = (Term) -> Int64]` fails at its
part `Term`. The refusal said only "nothing provides
`anthill.reflect.TypeValue[T = anthill.prelude.Option[T = Term -> Int64]]`". The made instance
now reports the part, as a stored fact's condition did (`TopFailure`): "its provider
`anthill.prelude.Option` was chosen, but `anthill.reflect.TypeValue[T = anthill.reflect.Term]`
beneath it does not hold: no impl provides anthill.reflect.TypeValue: its instances are made from
the type, for every sort but an abstract one (`sort T = ?`), …". The library's two repairs say the
same ("one made for every sort but an abstract one"), where they said "for a sort that is no spec".

**`Sp[A]` chooses the provider.** At the call, the dictionary's construction
(`dep_projection::written_requirement_carrier`) reads the positional of a requirement of a spec
with no parameter through what the call binds there, and asks that sort's provision only, as a
receiver does (WI-350). `req[A](a: A, xs: List[T = Sp]) -> Int64 requires Sp[A]`:
`req(car(n: 1), [car(n: 1), van(n: 2)])` and `req(van(n: 1), …)` answer 42. Under one search
they were refused, "constructing `Sp` is ambiguous among providers: Car, Van"
(`docs/measurements/077-s3b/tv/sp/`).

**Measured, the `anthill` CLI** (`docs/measurements/077-s3b/tv/review/`):

| program | answer |
|---|---|
| `tyOf(s)` over `s: Shape`, a spec, `T` unwritten | refused: "holds `s.T`, a slot the signature of the CALLING operation `ask` leaves unwritten", as `tyOf(w)` over `w: Wrap` is ("holds `w.V`") |
| `spec[C](s: Coll[T = C]) requires TypeValue[T = C] = tyOf(s)`, `spec(bag(x: 1))` | `Coll[T = Int64]` |
| `Error.reify` of a thunk declaring `Error[Shape]`, `Shape` a spec, in an operation | 1 (`ok`) |
| the same in a rule body, `specOk(?n)` | 1 |
| `tyOf(x)`, `catchIt(x)` over `x: Keyed[K = Float]`, `Keyed requires Desc[T = K]`, no `Desc` at `Float` | loads |
| `catchIt(keyed(1.5))`, the same | refused at the construction: "requirement `Desc[T = Float]` of `Keyed` cannot be supplied for the construction `Keyed.keyed`" |
| `admitsAt[P = Shape](Square)`, `Square provides Shape` | `false` (§8.2: a provider is not a subtype) |
| `admitsAt[P = Shape](Shape)` | `true` |
| `tyOf(t)` over `t: Term`; `Error.reify` of a thunk declaring `Error[Term]` | refused: "no row of `anthill.reflect.TypeValue` answers here, and none may be written"; the same of `TypePattern` |
| `Holder requires TypeValue[T = V]`, `Holder.vty(holder(v: 1))`, `vty` reading `V` | `Int64`; over `holder(v: "a")`, `String` |
| `SortProvidesInfo(sort_ref: ?s, spec: TypeValue[T = ?t])` | no solutions |

**The tests moved** (each followed a decision; none is newly refused):

| test | asserted at `1ae906acf` | asserts now |
|---|---|---|
| `wi869 …a_conditional_provisions_goals_answer_a_reflect_query` | 18 conditions of `Pair` | 16: no `TypeValue` row |
| `wi_hxgxf …a_sort_level_requires_opens_the_gate` | `Holder`'s stored row | `a_sort_level_requires_is_answered_at_the_construction`: `Int64`, `String` |
| `wi_hxgxf …the_type_pattern_rows_condition_holds_the_derivation_gate_open` | every sort's row stored | `no_type_value_row_is_stored`, and `Box[V = Int64]` answers |
| `wi_9wvt7_review5 …a_library_requirement_failing_at_another_spec_is_told_that_spec` | `tyOf(x)` at `Keyed[K = Float]` refused naming `Desc` | `a_sorts_requirement_is_asked_at_its_construction_not_at_its_type_value` |
| `wi_9wvt7_review5 …a_part_with_no_instance_is_said_and_a_variant_is_its_sort` | a spec: "no row answers" | a spec as a data sort: the caller's `C`, `s.T`; `Coll[T = Int64]` with the `requires` |
| `wi_9wvt7_review6 …a_parts_missing_instance_is_told_by_the_goal_it_failed_at` | the part refused naming `Desc` | `a_parts_type_value_holds_and_its_construction_is_asked_the_requirement` |
| `wi_9wvt7_review7 …a_requirement_in_scope_covers_an_arrow_only_at_its_own_binding` | — | `AnimalProvider` added ("Add a provider") |
| `wi_9wvt7_reify_rule_body …an_unfilled_pattern_slot_is_refused_where_it_is_written` | a spec payload refused | the row moves to `a_spec_as_the_payload_is_caught_in_a_rule_body`, 1 |
| `wi_n31xx …a_library_spec_with_no_answering_row_is_refused_naming_a_value` | a spec | an abstract sort (`Term`); a raised spec answers 1 |
| `wi_n31xx …a_provision_contract_at_no_type_value_names_no_row` | "for a sort that is no spec" | the part `TypeValue[T = Term]`, and "for every sort but an abstract one" |
| `wi_sqzpq …a_refused_pattern_advises_no_row` | refused at `Shape` | refused at `Term`; at `Shape`, `false` and `true` |
| `wi_m32c2 …the_slot_declares_at_every_placement_of_the_call` | — | `required` 42 (the carrier) |

The selection of the families these touch (`wi869`, `wi_411a7`, `wi_5cdn5`, `wi_64272`, `wi_9wvt7`,
`wi_hwd8a`, `wi_hxgxf`, `wi_m32c2`, `wi_n31xx`, `wi_sqzpq`, `wi_v69ps`): 466 passed, 0 failed.

**This step's own tests**: `tests/include/wi_v69ps_s3b_type_value_made_from_the_type_test.rs`. A
sort's `TypeValue` is its own whatever it requires (`Cat`, `Base3`, `BT2`); every type answers
itself (the shapes of the table above); a requirement's written carrier chooses the provider
(`Van`'s provider under `:- Gate[T = Van]`, which nothing provides: `req(car(n: 1))` answers 1,
`req(van(n: 1))` is refused naming `Gate[T = Van]`).

### Back-outs (MEASURED 2026-12-16)

Each piece switched off alone (a temporary switch, removed since), `anthill-core`'s `wi_tests`
binary, 10 864 tests (`docs/measurements/077-s3b/tv/backouts/`):

| switched off | fails |
|---|---|
| nothing | 0 |
| a spec's `TypeValue` (`type_value_is_made_for` false for a sort a `provides` names) | 38: the error boundaries and type patterns at a spec (`wi_9wvt7_error_reify` 20, `wi_bdvyw_boundary_pattern` 7, `wi_rdns4_shared_row_tail` 3, `error_row_admits` 2, `wi_atvc1` 2), and `a_spec_as_the_payload_is_caught_in_a_rule_body`, `review5 …a_part_with_no_instance_is_said_and_a_variant_is_its_sort`, `wi_n31xx …a_library_spec_with_no_answering_row_is_refused_naming_a_value`, `wi_sqzpq …a_refused_pattern_advises_no_row`; of the new file, `every_type_answers_itself` |
| `sort_type_value_instance` | 10 580: the standard library does not load, `Error.raise` at `EmptyStream` needing a `TypeValue` |
| the failed part's report | `wi_n31xx …a_provision_contract_at_no_type_value_names_no_row` |
| `spec_has_any_providers`' answer for `TypeValue` | `wi_9wvt7_type_value_bracket …a_type_argument_nothing_supplies_is_refused_at_load` |
| `receiver_less_call_names_no_instance`'s answer for `TypeValue` | `wi_64272 …h5_no_other_spec_answers_at_an_open_slot`, `wi_9wvt7_type_value_bracket …a_clause_in_scope_no_longer_answers_for_the_call` and `…a_type_value_call_names_its_type_argument_or_is_refused` |
| the written carrier (`written_requirement_carrier`) | `wi_m32c2 …the_slot_declares_at_every_placement_of_the_call`; of the new file, `a_requirements_written_carrier_chooses_the_provider` (`req(van(n: 1))` loads, answered by `Car`'s provision) |

The switch `ANTHILL_BACKOUT_ONE_SEARCH` is removed: `clause_is_dispatchable` is `!sort_is_data`.
After the removal, the families above and the new file: 471 passed, 0 failed.

### After the review (2026-12-16)

`/code-review high`, four findings:
- A requirement's written carrier at a variant (`req(circle(r: 1))` over `Shape provides Sp`):
  no change needed, MEASURED answering 1 (`docs/measurements/077-s3b/tv/sp/sub-carrier.anthill`);
  a constructor's value is typed at its sort.
- `sort_type_value_instance` answered a goal it could not build at a type argument with the
  tuple's refusal ("a tuple's … component"): it has its own now.
- `account_type_value_evidence` built a constant for a sort with no `TypeValue` (an abstract
  `sort T = ?`): it answers `None` there now, as the typer does.
- The evaluator's disagreement for a payload with no constant `TypeValue` names all three
  reasons.

### The gate (MEASURED 2026-12-16)

- `scripts/test.sh`: 36 binaries, 13 643 passed, 0 failed, 26 ignored (13 598 at `1ae906acf`).
- `scripts/families.sh`: green, no verdict moved.
- `ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p anthill-core`: 13 binaries,
  12 548 passed, 0 failed; recipe OBSERVED two-step.

## A call is held to the `requires` of the types it names (2026-12-16)

Asked of the user: refuse at load a sort whose own `requires` nothing provides ("`Cat` requires
`Animal`, which nothing provides")? The user (2026-12-16): "How we know, this can be depends from
the order. We should refuse when load call, for each we can't find provider".

A refusal at the declaration depends on what is loaded with it: a later load may provide
`Animal`. A call sees every provider it will ever see. So the refusal is at the call, at load.

### Two readings, measured with a probe

- **Broad**: every provider's own `requires` is an error where it fails, not a condition.
  `wi_tests`: 10 860 passed, 7 failed — six in `wi_41gh9_preferred_providers_test`, and
  `wi210_dispatch_test::dispatch_polymorphic_candidate_matches_any_per_call_value`. It undoes 078
  §2's decided hand-off: `Set.empty[T = Rank]()`, a `Rank` with an `Ord` and no `Hash`, answered
  10 and is refused, "unresolved: anthill.prelude.Hash[T = srank.Rank]" (`HashSet requires Hash[T
  = T]` is a condition of `HashSet`'s provision). And `Cat` with no provision of its own still
  answers 1: no provider of it is asked.
- **Narrow**: a goal is held to the `requires` of each type its bindings name, as a construction
  of that type is. Both `Cat` programs are refused; `Set.empty[T = Rank]()` answers 10. The probe
  moved 10 tests: seven were its own faults (a rigid type parameter checked, four; a `TypeValue`
  or `TypePattern` goal checked, three), three were real.

Built: the narrow reading. A provider's own `requires` stays a condition of its provision (078
§2).

### The rule, built

`synth::unmet_requirement_of_a_named_type`, asked in `resolve_inner` once a provision holds,
before the ranking:
- each binding written in full (`type_is_fixed`): a type parameter of a generic body is the
  caller's, and a variable is not yet a type;
- its sort's own `requires` (`direct_requires_chain_rc`) at the binding's arguments;
- each resolved; one nothing answers (`NoMatch`) refuses the goal, "`Cat`, a type the goal names,
  requires it: no impl provides rc.Animal; declare `provides rc.Animal[…]` …";
- not asked of `TypeValue` and `TypePattern`, made from the type whatever it requires;
- a requirement already on the stack, or with an open part, is not asked; one two providers
  answer is not this refusal.

A requirement in scope answers before any provision is asked, so it hands the type's `requires`
to the caller: `viaScope() requires Desc[T = Cat] = Desc[T = Cat].tag()` loads, and its caller is
refused.

**The wording.** At a provision's contract the failure is `FailedAt::OfType` and renders "'rc.WrapCat'
provides 'rc.Wrap', which requires 'rc.Desc', but `rc.Animal` does not hold: `rc.Cat`, a type the
goal names, requires it: …". Read as a chosen provider's failure, it said "its provider `rc.Cat`
was chosen", which no provider was. At a generic call the requirement's refusal ends with the
check's account. It had added "`rc.Cat` does provide `rc.Desc`, but no row of it answers at these
bindings", and with no provision on `Cat`, "declare `provides rc.Desc[T = rc.Cat]`": neither is
the repair (`RequirementRefusal::render`, a `failed_at` that the carrier's sort refines).

**The asking can grow.** A requirement is a goal, so the types it names are held to theirs.
Under `sort Foo[T] requires Desc[T = Foo[T = Option[T = T]]]`, asking `Foo[T = Int64]`'s asks
`Foo[T = Option[T = Int64]]`'s, and so on: a stack overflow, MEASURED. So the check keeps the path
of types whose `requires` it is asking (`TYPES_UNDER_CHECK`, a thread-local, each entry taken out
where its asking ends). A type met again at a larger type than one on the path is refused: the
earlier type embeds in it (`type_embeds`, homeomorphic embedding). Every endless chain of types
meets such a pair (Kruskal's tree theorem). A type met again as itself is being asked already.
The test may refuse early: `requires Desc[T = Foo[T = Option[T = Int64]]]`, one larger type and no
more, would end a turn later, and is refused all the same.

An older overflow, not this step's: a provision whose condition asks its own spec at a larger
type, `provides Desc[T = Foo[T = A]] :- Desc[T = Foo[T = Option[T = A]]]`, overflows the stack
with no `requires` in the program (`rc/cond-growing.anthill`), so the new check does nothing there.

### Measured, the `anthill` CLI (`docs/measurements/077-s3b/rc/`)

"Before the check" is the tree with `unmet_requirement_of_a_named_type` answering nothing.

| program | before the check | now |
|---|---|---|
| `rc-novalue`: `go()`, `goGeneric()` | 1, 1 | refused at both, naming `Cat` and `Animal` |
| `rc-novalue-noown` (no provision on `Cat`) | 1, 1 | refused at both |
| `rc-novalue-provided` (`AnimalProvider`) | 2, 2 | 2, 2 |
| `rc-novalue-noown-provided` | 1 | 1 |
| `rc-novalue-noreq` (`Cat` without `requires`) | 2, 2 | 2, 2 |
| `rc-novalue-spec` (`Animal` declares `legs`) | 1, 1 | refused: "nothing provides `rc.Animal`, and its operation `rc.Animal.legs` has no body …" |
| `rc-rule`: `viaRule(?r) :- Desc[T = Cat].tag(?r)` | 1 | refused; with `AnimalProvider`, 2 |
| `rc-contract`: `WrapCat provides Wrap[T = Cat]`, `Wrap requires Desc[T = T]` | loads | refused: "… but `rc.Animal` does not hold" |
| `rc-scope`: `viaScope`, its caller | loads; 1 | `viaScope` loads; the caller is refused |
| `set-rank`: `Set.empty[T = Rank]()` | 10 | 10 |
| `provider-condition`: `ViaRed requires Red`, nothing provides `Red`; `Plain` | 2 | 2; with `RedProvider`, ambiguous (both answer) |
| `rc-growing`, `rc-mixed-growing` | 3, 3 | refused: "asking the `requires` of `grow.Foo[T = Int64]` asks again for those of `grow.Foo[T = Option[T = Int64]]`, a larger type that holds it, …"; with the check and no guard, a stack overflow |
| `rc-grow-once` | 3 | refused, early |
| `cond-growing` (no `requires`) | stack overflow | stack overflow |
| `rc-same-type`: `requires Desc[T = Foo[T = T]]` (2026-12-17) | not measured | 3 |
| `rc-same-type-show`: `requires Show[T = Foo[T = T]]`, `FooShow` (2026-12-17) | not measured | 3 |

**The test moved**: `wi_qmfc5_typed_head_anchor_test::a_refining_carrier_answers_the_same_in_both_tiers`.
Its `refining()` program has `sort Sub requires Leaf` and nothing providing `Leaf`; `checked(sub(),
?r)` answered 7 through `Leaf`'s provision of `Desc`, and is refused now. The program gains `sort
LeafProvider provides Leaf end` ("Add a provider") and answers 7; the test asserts too that without
it the goal at a `Sub` is refused.

**This step's tests** (in `wi_v69ps_s3b_type_value_made_from_the_type_test.rs`):
`a_call_is_held_to_the_requires_of_the_types_it_names` (the body, the generic call, the rule, the
contract; with `AnimalProvider`, 2 or 1),
`the_refusal_names_a_provider_of_the_requirement_as_its_repair`,
`a_requirement_in_scope_hands_the_types_requires_to_the_caller`,
`a_providers_own_requires_stays_a_condition_of_its_provision`,
`a_type_met_again_at_a_larger_type_is_refused`. The last gained its control on 2026-12-17: under
`requires Desc[T = Foo[T = T]]` and `requires Show[T = Foo[T = T]]`, `go()` answers 3. Only the
`Show` one meets `Foo[T = Int64]` again on the path; the `Desc` one's requirement is the goal being
resolved, skipped before the path is read.

### Back-outs (MEASURED 2026-12-16)

Each piece switched off alone (a temporary switch, removed since). `wi_tests`, 10 879 tests, at
opt-level 2, where the table says so; otherwise the tests named (`rc/backouts.txt`):

| switched off | fails |
|---|---|
| nothing | 0 |
| the check (`unmet_requirement_of_a_named_type` answering nothing), `wi_tests` | 5: `wi_qmfc5 …a_refining_carrier_answers_the_same_in_both_tiers`, and of the new tests all but `a_providers_own_requires_stays_a_condition_of_its_provision`, which pins what the check does not ask |
| only written types (`type_is_fixed`), `wi_tests` | 4: `wi_fcmja_member_type_value_test`'s `off_a_lambdas_binder_an_open_member_is_refused`, `t10_over_num_the_clause_is_supplied_from_the_parameter`, `the_spec_program_answers_as_written`; `wi_wn9p8 …a_forward_through_a_requirement_runs_in_every_spelling` |
| not asked of `TypePattern` (`library_instances`), `wi_tests` | 3: `wi_9wvt7_review5 …a_sorts_requirement_is_asked_at_its_construction_not_at_its_type_value`; `wi_sqzpq_type_pattern_test`'s `a_generic_caller_forwards_or_builds_the_pattern`, `admits_through_a_slot`. A `TypeValue` goal never reaches the check: `sort_type_value_instance` answers it first |
| the path (`TYPES_UNDER_CHECK`), the growth test | the binary aborts, its stack overflowed |
| a type met again as itself counted as grown, the growth test (2026-12-17, unoptimized) | its `Show` control: refused as grown from `Foo[T = Int64]` itself; the `Desc` one passes either way |
| the advice set aside (`RequirementRefusal::render`), the new file | `the_refusal_names_a_provider_of_the_requirement_as_its_repair` |
| `FailedAt::OfType`'s wording (read as `Below`), the new file | `the_refusal_names_a_provider_of_the_requirement_as_its_repair` |

### The review (/code-review high, 2026-12-16)

Seven findings:
- Fixed: a verdict reached while a type's `requires` are being asked depends on the path, and
  `resolve_in_empty_scope` kept every verdict by the goal alone. It keeps none while the path is
  non-empty now.
- Fixed: a requirement that resolved `Undecided` passed. It refuses the call as undecided now, as
  a provision's undecided condition does (078 §2), and renders as `OfType`. `Cyclic` passes: it
  leads back to a goal being resolved, decided where that goal is asked.
- Neither fix has a test of its own: no program was found that reaches the cache or an undecided
  requirement from inside a check.
- No change: the advice is set aside also where the carrier's own `requires` failed as a
  condition of its provision (078 §2). The account names that requirement the same way, and its
  repair is the same: a provider of it.
- No change: the growth refusal names the refused goal as the one that does not hold; the
  account that follows says why.
- Not done: `type_embeds` has no memo (the types and the path are short), and a type's
  `requires` are asked again at every goal naming it; the gate's time is the measure.
- Older, not this step's: a provision whose condition asks its own spec at a larger type
  overflows the stack (`rc/cond-growing.anthill`). For the user.

### The gate (MEASURED 2026-12-16)

- `scripts/test.sh`: 36 binaries, 13 648 passed, 0 failed, 26 ignored (13 643 before the check,
  and five new tests). 413 s, as before (425 s).
- `scripts/families.sh`: green, no verdict moved.
- `ANTHILL_PROVISION_ORACLE=1 ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p
  anthill-core`: 13 binaries, 12 553 passed, 0 failed; recipe OBSERVED two-step, oracle OBSERVED
  on. The check is asked inside every provision's contract check, which a seal narrows: a later
  load only adds providers, and the check refuses only where none answers, so a held verdict
  cannot flip. The oracle agrees.
- The same on the shared base: 12 553 passed, 0 failed, oracle on.
- The cost: `wi_tests` finished in 126.8 s with the check and 128.2 s with it switched off (the
  back-out runs, opt-level 2). Two runs above took hours of wall time: the machine slept, and the
  test harness's own clock, which a suspension stops, read 266 s for `wi_tests`.
- `ANTHILL_TEST_NODE_CARRIER=1 scripts/test.sh`: 36 binaries, 13 619 passed, 29 failed — every
  test of `wi_scpw9_set_map_spec_values_test` (15) and `wi_zy2bq_map_equality_test` (13), and
  `wi839_call_bracket_channel_test::a_fact_head_and_a_constraint_bracket_are_refused_too`. The
  same 29 fail at `1ae906acf` (MEASURED in a worktree, the three files): older than this step.
  Each is refused "the bracket of `anthill.prelude.Map.empty` in a fact binds a type a stored term
  cannot hold": the check in `load.rs` asks a fact's bracket for a `Value::Term`
  (WI-20261129-ZY2BQ), and under the switch a written type rides an occurrence. A reader that
  matches the carrier, for the user.

### The spec text (2026-12-17)

Agreed one change at a time:
1. §5.2, after "A construction owes its sort's requirement…": "**A goal owes the requirements of
   the types it binds, as a construction does**", the `Cat`/`Animal` program, the generic call,
   the requirement in scope, and a provider's own `requires` as a condition (§8.7). "Apply as
   shown"; then written with positional type arguments (below).
2. §5.2, after change 1: "**A type asked again with parts added is refused**", the `Foo` program,
   a provision's condition on the way, the one-turn `requires` refused too, and a type met again
   as itself not asked twice. "Apply both as shown", positionally, with change 1's rewrite.

The growth refusal's message said "each turn grows the type: the asking never ends", which
`rc-grow-once` does not bear out: its asking would stop one turn later. It says change 2's words
now (MEASURED, `rc/pos/growing.anthill`): "asking the `requires` of `growp.Foo[T =
anthill.prelude.Int64]` asks those of `growp.Foo[T = anthill.prelude.Option[T =
anthill.prelude.Int64]]`, which is `growp.Foo[T = anthill.prelude.Int64]` with parts added: a type
asked again with parts added is refused, as such asking may never end".

Still to agree: §5.4's "Every `TypeValue` instance is derived"; §8.2's "a requirement of it passes
nothing at run time".

**Positional type arguments** (asked by the user, 2026-12-17). The examples of changes 1 and 2
written positionally (§2, "positional bindings"; `rc/pos/`) give the same verdicts as the named
ones, the `anthill` CLI: `Desc[Cat].tag()` and `tagAt[Cat]()` refused, naming `Cat` and `Animal`;
with `AnimalProvider`, 1 and 1; `requires Desc[Foo[Option[T]]]` and `Desc[Foo[Option[Int64]]]`
refused with the growth message; `requires Desc[Foo[T]]`, 3; `Set.empty[Rank]()`, 10. The refusals
print each type in the named form (`growp.Foo[T = anthill.prelude.Int64]`).

**Change 3, measured** (the `anthill` CLI, `docs/measurements/077-s3b/tv/made/`, written
positionally): `type_value[Cat]()` under `Cat requires Animal`, nothing providing `Animal`, is
`Cat`; `type_value[Option[Int64]]()` is `Option[T = Int64]`; `type_value[Nothing]()` is `Nothing`;
`type_value[List[Nothing]]()` is `List[T = Nothing]`; `TypePattern.admits[Cat](Cat)` is `true` and
`…(Int64)` `false`; `type_value[Option[(Term) -> Int64]]()` is refused at `TypeValue[T = Term]`;
`type_value[B]()` in `tv[B]()` with no `requires` is refused ("missing `requires TypeValue[T = …]`
on `tv3p.tv`"); `provides TypeValue[Mine]` is refused. That last refusal's detail
(`load.rs`, `LoadError::HandWrittenTypeValue`) says "DERIVED by the loader … the loader derives
each sort's instance", which this step made false: nothing is stored, the instance is made at
the call. It is to say change 3's words.

**Which types have none** (asked by the user, 2026-12-17: "abstract type with unfilled
type-parameters have no TypeValue"). Measured (`tv/made/tv3-open.anthill`,
`tv3-abstract.anthill`): an abstract type has none of its own — a type parameter, which a
`requires TypeValue[B]` supplies (`tvr[Int64]()` is `Int64`), and a sort a namespace declares `= ?`:
`type_value[…]()` is refused at a program's `sort Money = ?` and at the library's `Symbol` and
`FactRef`, as at `Term`. A sort whose type leaves a parameter unwritten is not abstract:
`type_value[Option]()` is `Option`.

**`TypePattern`** (the user, 2026-12-17: "TypePattern, which is extension of TypeValue which
support unfilled type parameters"). Measured (`tv/made/tp3.anthill`, `tp3-abstract.anthill`):
`TypePattern.admits[Option](Option[Int64])` and `…(Option[String])` are `true`;
`TypePattern.admits[Option[Int64]](Option[String])` is `false`, `…(Option[Int64])` `true`;
`TypePattern.admits[Money](Int64)` over `sort Money = ?` is refused at `TypeValue[T = tp3x.Money]`:
the pattern stands on the type's `TypeValue`.

**`TypePattern` beside `TypeValue`** (the user, 2026-12-17: "If TypeValue exists for Option[?],
than why we need TypePattern?"; "In this case we should remove TypePattern and use TypeValue
instead"). Measured (`tv/made/open-tv*.anthill`, `open-tp*.anthill`): `type_value[Option[?]]()`
is `Option`, and `TypePattern.admits[Option[?]](Option[Int64])` and `…(Option[String])` are
`true`; a wholly open type is refused by both, `type_value[?]()` and `TypePattern.admits[?](String)`.
Its one provision is `TypeValuePattern provides TypePattern[T = T] :- TypeValue[T = T]` with
`admits(t) = type_admits(T, t)`: `TypeValue` and the subtype test. One case differs: a boundary
over a thunk whose only `Error` label is the bare one has the pattern `?`, its evidence built by
the typer, the slot a wildcard (`wi_bdvyw_boundary_pattern_test`); `TypeValue` has none there.
Removing it touches the stdlib (`TypePattern`, `TypeValuePattern`, `Error.reify`'s `requires`),
the typer's pattern building (`slots::fix_boundary_patterns`, `synth::pattern_goal_opened`,
`slots::open_pattern_slots`), the run's boundary, 14 test files and the spec's `TypePattern`
passages.

**`Term` has no `TypeValue`: no principle found.** The rule known from Haskell's `Typeable`, Scala's
`ClassTag` and Rust's `TypeId`: a type known where it is used has one; a type variable has none of
its own, and what fixes it passes it in (`requires TypeValue[B]`). §8.2 reads `sort Handle = ?` as
an opaque sort with values of its own, a type known by its name. The exception is the old loader's,
which stored a row only for a sort with a `SortInfo` fact.

**A wildcard in `TypeValue`** (the user, 2026-12-17: "Why TypeValue can't represent wildcard?";
"Maybe this is a problem with Term - we should add wildcard to TypeValue"). No reason is recorded
beyond the rule (kernel-language §5.4: "The open slot answers only beneath a sort's instance. A
type nothing fixes at all names nothing"). Beneath a sort a parameter left out is the `Unwritten`
marker (`Dictionary(Dictionary(impl: Unwritten), impl: Option)`); at the top there is no sort to
hold it, and the typer reads a top-level `?` as a type parameter owed a `requires` (MEASURED:
`type_value[?]()`, "expected `requires TypeValue[…]` covering abstract type parameter"). What the
rule guards against is a type someone knows and did not pass read as "any": before
WI-20260921-28TAT a boundary whose `T1` nothing grounded caught every payload, silently. That is a
rigid parameter's case, and beneath a sort the typer already tells it from a written `?`
(`Option[?]` is `Option`; `Option[B]` needs `requires TypeValue[B]`). The `?` of `sort Term = ?` in
a namespace is another `?`: an opaque type with values of its own (§8.2), whose `TypeValue` would be
`Term`, not the wildcard.

**"TypeValue should be for concrete types"** (the user, 2026-12-17, then "Maybe Term should be
opaque type"). Found: 065 (2026-09-19), "a rigid type is a value only where a requirement says so",
and a concrete sort's `TypeValue` is derived at no cost (`Cell[V = Int64]`); 071 (2026-10-16),
"`TypeValue` alone is not the repair. It has no instance at an open slot, and that is correct, since
`type_value()` must answer one type" — which is why `TypePattern`, a set of types, was added beside
it. §8.2 already reads a namespace's `sort Handle = ?` as "declared opaque", with values of its own.
So `Term` is one type, and under 065/071 has a `TypeValue` of its own; the wildcard is a pattern's,
and `TypePattern` keeps it. 074 H5's `type_value[Option]()` is the constructor `Option`, one value.

**Where the code drifted from 065/071** (the user, 2026-12-17: "But later, implementation drifted
from this"; "or sort"). Two ways:
1. Too little — an opaque sort has none. 065 §2: "Every sort gets its `TypeValue` instance from the
   loader"; §8.2 reads `sort Handle = ?` as declared opaque. The loader never stored one for a
   namespace's `sort X = ?` (no `SortInfo` fact), and this step kept that (`type_value_is_made_for`).
   Declaring `Term` as `sort Term end` instead would move it to §8.2's class whose values are its
   providers', which a term handle is not: the rule is what to change, not the declaration.
2. Too much — a slot left open has one. 071: "It has no instance at an open slot, and that is
   correct, since `type_value()` must answer one type", `tyOf(none())` measured refused. 074 stage 8
   (H5) reads a parameter left out as the bare constructor: `tyOf(none)` is `Option` (§5.4), and
   `type_value[Option[?]]()` is `Option` (MEASURED 2026-12-17). For `Monad[M = Option]` the
   constructor is one value; for `none()`'s type, `Option[T = ?]`, a set of types is read as one.

**The dilemma** (the user, 2026-12-17): "or TypeValue for concrete types (so it should not support
bare Option), or we have no difference between TypeValue and TypePattern, because write admit on
top of TypeValue is more easy."
- Concrete only (071): `type_value[Boom]()`, `tyOf(none)` refused again. It undoes 074 H5 in value
  position: §5.4's `viaTv() = tv[X = Option]()`, `viaNone() = tyOf(none)` and `viaDict() =
  tOf(Dictionary.instance[Mon[M = Option]]())`, each `Option` now, would be refused — a spec over a
  type constructor could no longer read its constructor as a value.
- One spec: `TypeValue` holds a type with parts left out, as it does since H5, and `type_admits`
  reads a part left out as any type (MEASURED: `TypePattern.admits[Boom](Boom[Int64])` is `true`,
  the row being `admits(t) = type_admits(T, t)`). `TypePattern` and `TypeValuePattern` go;
  `Error.reify` requires `TypeValue[T1]` and asks `type_admits`; a wholly open `?` gets a
  `TypeValue` for the boundary over a bare `Error`. A type parameter still owes its `requires`.
Either way `Term`, an opaque sort, gets its own `TypeValue`.

### Decided: one spec, `TypeValue` (2026-12-17)

The user: "We have very simple dillema -- or TypeValue for concrete types (so it should not support
bare Option), or we have no difference between TypeValue and TypePattern, because write admit on
top of TypeValue is more easy then creating parallel type"; then "Yes, remove TypePattern". The
next step, after this one is committed:
- `TypeValue` holds a type with parts left out, as it does since 074 H5; `type_admits` reads a part
  left out as any type.
- `TypePattern` and `TypeValuePattern` are removed. `Error.reify` requires `TypeValue[T1]` and asks
  `type_admits`.
- A wholly open `?` gets a `TypeValue`, for a boundary over a bare `Error`.
- A type parameter still owes its `requires TypeValue[B]`: a type the caller knows and did not pass
  is not read as any type.
- `Term`, and every sort a namespace declares `= ?` (opaque, §8.2), gets its own `TypeValue`. The 13
  tests that pin the refusal at `Term` move, and §5.4's examples of a type with none change.

This step's §5.4 text describes today's behavior; the next step rewrites it.

Step order now: this step's commit; one spec, `TypeValue`; the `SortDomain` step; d29/d54 and
spec/one; 6c, 6d, 6e; 6f.

**How the loader tells an opaque sort** (the user, 2026-12-17: "Also, we should change Term from ?
to opaque sort"; "Why we can't use sort Term {}" / "sort X end"; "How loader determinate opaque
sort?"). One place, the scan's pass 1 (`load.rs`, `Item::AbstractSort` with definition `?`): where
a sort encloses `sort X = ?`, `X` is that sort's type parameter (`add_type_param`); where none does —
a plain namespace — `X` is recorded opaque (`kb.opaque_sorts`, proposal 074 §2). One spelling, two
meanings, told apart by the place; the declaration site is filed as a type parameter in both
("a binder spelling"). Seven sorts are opaque so: `Term`, `FactRef`, `Symbol`, `SourceId`,
`NodeOccurrence`, `ConstraintId` (`anthill.reflect`) and `Type` (`anthill.prelude`).
`sort Term end` would have a `SortInfo` fact, so a `TypeValue`, and another class: no constructor
and no operation of its own (`Term` has none) is `SortClass::OperationFree`, whose values are its
providers' (`sort KVStore`, a `MemStore`), where opaque is `OwnValues`, the host's. `Symbol` and
`Type` provide `Eq` at themselves, which is `OwnValues` either way. Not measured: whether the class
change shows anywhere for `Term`.

**Keeping `?`, an opaque sort can have a `TypeValue`** (the user, 2026-12-17: "If we will keep '?':
TypeValue exists for opaque sort?"). MEASURED with a temporary probe (removed): `type_value_is_made_for`
answering also for a sort in `kb.opaque_sorts`. Probe on: `type_value[Term]()` is `Term`, `[Money]`
`Money`, `[Symbol]` `Symbol`, `[FactRef]` `FactRef`, `[Type]` `Type`, `[Option[(Term) -> Int64]]`
`Option[T = Function[A = Term, B = Int64, E = {}]]`; probe off, all six refused at load
(`tv/made/tv-opaque.anthill`). And `sort Money2 end` has one today: `type_value[Money2]()` is
`Money2` (`tv/made/tv-end.anthill`). So the spelling does not decide it.

**Where the opaque mark is read** (the user: "How opaque sort is differ from non-opaque? Where is
used, that sort is opaque?"). `kb.opaque_sorts` is read in two functions, both `typing/provision.rs`:
- `has_values_by_declaration`: opaque is `SortClass::OwnValues`, "an abstract sort with values of its
  own". `sort Term end` — no constructor, no operation of its own, provides nothing — would be
  `OperationFree`, "an abstract sort with no operation, whose values are its providers'".
- `own_values_by_a_provision_alone`: `Symbol provides Eq[T = Symbol]` makes no value unless the sort
  is opaque.
The class is read at nine lines. For a sort like `Term` one decides anything: `fill_derive.rs`
`why_no_outer_type_test` — opaque has no `SortDomain` ("its values are its own … no check of them is
built yet"), `sort Term end` one checked only at load. Three read the sort as a provider
(`synth.rs` `unsupplied_operation` and `open_parameters_read`, `call_class.rs`
`parameterless_provider_call`); `Term` provides nothing. Four are wording (`instances.rs`,
`sealed.rs` `class_phrase`, `synth.rs` the advice "written at `Self`"). Apart from the mark, `?` at
namespace level has no `SortInfo` fact: no `TypeValue`, and no operations list (`Term` has none).

**`SortInfo` should show all sorts** (the user, 2026-12-17: "the situation with SortInfo also bad --
SortInfo should show all sorts"; "Where is used, that SortInfo is not found?"). The loader writes a
`SortInfo` in two places only, `exit_sort_with_body` (kind "sort" or "enum") and `load_entity` (kind
"entity"); an opaque sort and an alias get none, a type parameter none either (it is listed in its
sort's `parameters`). The schema (`reflect.anthill`, `entity SortInfo`) still names a kind "abstract"
with "definition: Var for abstract sorts", which nothing writes, in rustland or scaland. Readers that
take a missing record as "not a sort":
- `typing/synth.rs` `type_value_is_made_for`: no `TypeValue` (meant for a type parameter; it shuts
  out an opaque sort too).
- `typing/sorts.rs`, checking a load's clauses: a rule whose domain has none is read as written at
  namespace level, and is not checked as a sort's rule.
- `reflect/typing.anthill` `is_entity_of`: the `SortInfo` join tells a sort from a namespace.
- `read_sort_infos` (`eval/reflect_builtins.rs`, `anthill-stl` `reflect/bridge.rs`): reflection
  listing a namespace's sorts does not list an opaque sort.
- `typing/sorts.rs`, the typer's per-sort loop: a sort with none is skipped (justified only for a KB
  loaded without reflect).
The other readers read the record's lists (constructors, operations, parameters, requires), which
are empty for an opaque sort. Not checked: whether a caller of `sorts_and_own_ops` tells a sort with
no entry from one with an empty list.

**A provider that does not implement a member** (the user, 2026-12-17: "What means: a provider that
leaves out a member of a spec"; "leaves out - not implement?"). `Ticker` declares `operation now()
-> Int64` with no body and has no type parameter; `Ticker.now()` runs the provider's `now`.
MEASURED (`docs/measurements/077-s3b/opaque/`):
- `supplies`: `sort Clock provides Ticker` with `operation now() -> Int64 = 42`: `tick()` is 42.
- `leaves-out`: `sort Clock provides Ticker end`, no `now`: `tick() = Ticker.now()` is refused at
  load, "its provider `lo2.Clock` supplies no `now` that runs, and `lo2.Ticker.now` has no body: give
  `lo2.Clock` a member `now`".
- `leaves-out-opaque`: `sort Handle = ?` with `namespace Handle provides Ticker end`, no `now`: loads
  clean, and `?x <=> tick()` answers no value (one conditional solution, `unify(?x, tick)`
  undischarged). The check (`synth.rs` `unsupplied_operation`) skips a provider with values of its
  own, for one whose value is a dictionary that holds the member (`Mid` beside `W provides Mid`); an
  opaque sort's value is the host's and holds none. So here the opaque mark lets a missing member
  through to run time.

**No test depends on the opaque mark** (the user, 2026-12-17: "why we need opaque sorts at all.
Where (not in iternal logic, but during decision) the opaque reader is called - directly or
indirectly?"). MEASURED: a temporary switch (removed; `provision.rs` is as committed) made both
readers of `kb.opaque_sorts` ignore it; the full `scripts/test.sh` ran with it on: 36 binaries,
13 648 passed, 0 failed — the count of the last gate. The control that the switch took:
`opaque/leaves-out-opaque` loads with it off and is refused at load with it on ("its provider
`lo3.Handle` supplies no `now` that runs"), as `leaves-out` is. By the code: the mark sets the class
(values of its own, not a marker) and feeds the domain decision; the domain is never asked for an
opaque sort (a domain job comes only from a sort's body or an `entity`); `Term`, `Symbol` and `Type`
have values of their own by their provision at themselves anyway; the left-out-member check and a
member call inside the sort (`call_class.rs` `parameterless_provider_call`) act only for a spec with
no type parameter; the rest is wording. The one decision found that the mark changes is the hole
above, which the user's rule closes: "I think we should remove 2 at all"; "provider should
implement operations directly or indirectly".

### A provider implements each operation, directly or through its providers (built 2026-12-17)

Decided with the user: "I think we should remove 2 at all"; "provider should implement operations
directly or indirectly"; then "yes, agree", to build it in this step. `synth.rs`
`unsupplied_operation` no longer passes over every provider with values of its own:
`implements_operation` asks each body-less operation of the provider directly (its member, or one
its provisions supply), and of a provider with values of its own through its providers too —
where it has one and each implements it. The refusal names them: "give `lo5.Mid` a member `name`,
or each of its providers (`lo5.W`) one". MEASURED (`docs/measurements/077-s3b/opaque/`; before =
`ANTHILL_BACKOUT_INDIRECT`, a temporary switch that restores the skip):

| program | before | after |
|---|---|---|
| `supplies` (`Clock` implements `now`) | 42 | 42 |
| `leaves-out` (`Clock` does not) | refused | refused |
| `leaves-out-opaque` (`sort Handle = ?`, no `now`) | loads, no value | refused |
| `opaque-implements` (`Handle`'s secondary entry has `now() = 7`) | loads, no value | refused |
| `via-providers` (`Mid.other(m: Self) = Sp.name()`, `W provides Mid`, `W` has `name`) | 42 | 42 |
| `via-providers-missing` (`W` has no `name`) | loads, no value | refused, naming `W` |
| `via-providers-top` (`drive() = Sp.name()` at top level, `W` has `name`) | loads, no value | loads, no value |

`opaque-implements`: the operation table a member is found in (`load.rs` `build_sort_ops_table`) is
built from `SortInfo` facts (`sorts_and_own_ops`), and an opaque sort has none, so `Handle.now` is
seen neither by the typer nor at run time. The refusal's advice, "give `lo7.Handle` a member `now`",
is wrong there. `SortInfo` for every sort fixes it. `via-providers-top`: the top-level call passes
`Mid`'s own dictionary (`call_class.rs` `parameterless_provider_call`, `DeferToDictionary`), with no
value to run `W`'s member at; the route through providers is right only inside `Mid`'s own
operation that receives `Self`, which takes the dispatch path. Tests `wi_ck7pp`, `wi_q2c01`,
`wi_2ksaa`, `wi_v69ps`, `wi_9bkz4`: 243 passed, 0 failed.

**Only in a call that runs for an argument** (the user, 2026-12-17: "Yes, refuse B", after "what
means 'at a value of provider'?!!" and "can we find other words?": what tells the call which `name`
to run — in `Mid.other(m: Self) = Sp.name()` the argument `m` does, in `drive() = Sp.name()` nothing
does). `implements_operation` takes the route through a provider's providers only where
`CALLS_FOR_AN_ARGUMENT` names the call's provider and spec: `apply.rs` pushes it around the call's
own dispatch where the call is written in a member of a provider with values of its own that runs
for its argument (`entered_at_an_instance_of`, the test `call_class.rs` `parameterless_provider_call`
makes). The dispatch memo and the empty-scope memo keep no verdict reached under it. The advice names
the providers only there. MEASURED (CLI; before = the skip restored by a temporary switch, removed):

| program | before | after |
|---|---|---|
| `supplies` | 42 | 42 |
| `leaves-out` | refused | refused |
| `leaves-out-opaque` | loads, no value | refused |
| `opaque-implements` | loads, no value | refused (its `now` not seen) |
| `via-providers` (`Mid.other(w())`) | 42 | 42 |
| `via-providers-missing` (`W` has no `name`) | loads, no value | refused, "or each of its providers (`lo5.W`) one" |
| `via-providers-top` (`drive() = Sp.name()`) | loads, no value | refused, naming no provider of `Mid` |
| `via-requires` (`viaReq() requires Sp = Sp.name()`) | loads, no value | refused at `viaReq()`: "requirement `lo8.Sp` cannot be supplied" |
| `via-two-providers` (`V provides Mid`, no `name`) | 42 | refused, "(`lo9.W`, `lo9.V`)" |
| `via-spec-member` (`Sp.greet(s: Self) = Sp.name()`, `Sp.greet(w())`) | 42 | 42 |

`via-two-providers` answered 42 for the `W` it was given; `other`'s body runs for any `Mid`, and a `V`
has no `name`. Tests (`wi_v69ps_s3b_type_value_made_from_the_type_test`, the section "A provider
implements each operation, directly or through its providers"): four; with the skip restored, the
three refusals fail ("expected a refusal, got a clean load") and the control passes. `wi_ck7pp`,
`wi_q2c01`, `wi_2ksaa`, `wi_v69ps`, `wi_9bkz4`: 243 passed, 0 failed. The spec's sentence on this is
§5.4's "At the provision" bullet: a sub-interface "may leave the operations to them"; it says nothing
of a call with no value.

**`Self` or the sort in full** (the user, 2026-12-17, on the spec text: "receives Self or
equivalent (i.e. full form, like List[T])"). MEASURED, the code reads them alike
(`entered_at_an_instance_of` reads the enclosing sort, not how the parameter is written):
`full-form` (`other(m: Mid)`) 42; `full-form-param` (`sort Mid` with `sort T = ?`, `other(m: Mid[T])`,
`W provides Mid[Int64]`) 42; `full-form-param-self` (the same with `m: Self`) 42; `full-form-missing`
(`m: Mid[T]`, `W` has no `name`) refused, "give `lo14.Mid` a member `name`, or each of its providers
(`lo14.W`) one".

**Spec text, change 5** (agreed 2026-12-17, "Apply as shown", after "receives Self or equivalent
(i.e. full form, like List[T])"): kernel-language.md, the "At the provision" bullet under "A
body-less operation must have something that can run it", after "it may leave the operations to
them": "A sub-interface leaves an operation to its providers only for a value of it. A call written
in one of its operations that receives a value of it — typed `Self`, or the sort in full (`Mid`,
`List[T]`) — runs for that value. …"

**Review of the provider rule (2026-12-17, `/code-review high`).** Six findings. Fixed:
- a provider reached through a sort with a dictionary on the way (`W provides Mid2`, `Mid2 provides
  Mid`, `Mid2` declaring nothing) was refused; the walk now goes on through any provider without
  constructors (`sort_is_data`), and the advice names such providers too. MEASURED 42 after;
  test `a_provider_reached_through_a_sort_on_the_way_implements_the_member`;
- `resolve_in_empty_scope` read its memo under the mark; it now neither reads nor writes it there;
- the comment above the refusal still said "where no operation of `Mid` receives `Self`".

Open, for the user:
- `Mid` with no provider yet is refused (a library that leaves the providers to a program cannot
  load: `Sp`, `Mid provides Sp`, `other(m: Self) = Sp.name()` alone is refused, "give `rv3.Mid` a
  member `name`"); and a provider added in a later load is not held to the call typed in an
  earlier one;
- a bracket naming the sub-interface, `Sp.name[Sp = Mid]()` in `Mid.other(m: Self)`, runs `m`'s
  provider's `name` (MEASURED 42);
- an opaque provider that writes the member is told to add it (the `SortInfo` gap).

Related groups (`wi_ck7pp wi_q2c01 wi_2ksaa wi_v69ps wi_9bkz4`): 248 passed, 0 failed.

### Each provider is held at its provision (built 2026-12-17)

Decided with the user (2026-12-17, "1 - yes"): where `Mid` has no provider yet, the call in
`Mid.other(m: Self)` is accepted, and each provider of `Mid` is held to `name` where it is declared
— in this load or a later one.

Built:
- the call (`synth::implements_operation`): in a call that runs for an argument, a provider that
  leaves its operations to its providers (`leaves_operations_to_its_providers`: no constructors, not
  opaque) implements the operation; the walk of its providers at the call is gone, and so is the
  advice "or each of its providers (…) one";
- the provision (`coherence::check_operations_left_to_providers`, called from
  `check_provider_operations`, which every load runs over every provision): a provider whose values
  are its own (`provider_owes_operations`, or opaque) that reaches a spec with no parameter through
  sorts without constructors (`W provides Mid`, `Mid provides Sp`; `W provides Mid2`, `Mid2 provides
  Mid`) implements each body-less operation of it itself, or a sort on the way does
  (`synth::implements_directly`, the call's test). Refused as `UnbackedProviderOperation`, with
  `derived_from` the provision written on the provider: "'lo5.W' provides 'lo5.Sp' but backs no
  operation 'lo5.Sp.name' (no default on 'lo5.Sp', no own 'name' on 'lo5.W') — note 'lo5.Sp' is not
  written on this carrier: it is DERIVED from its `provides lo5.Mid`, because 'lo5.Mid' forwards to
  'lo5.Sp'. Back the operation, or drop the `provides lo5.Mid`". A spec the provider provides itself
  is the existing walk's.

MEASURED (CLI):

| program | first cut | now |
|---|---|---|
| `via-providers` | 42 | 42 |
| `via-providers-missing` (`W` has no `name`) | refused at the call | refused at `W provides Mid` |
| `via-two-providers` (`V` has no `name`) | refused at the call | refused at `V provides Mid` |
| `full-form-missing` | refused at the call | refused at `W provides Mid` |
| `via-providers-top`, `via-requires` | refused at the call | refused at the call |
| `rv2` (`W provides Mid2`, `Mid2 provides Mid`) | 42 | 42 |
| `Sp` and `Mid` alone (a library) | refused at the call | loads |

A later load (test `a_provider_a_later_load_adds_is_held_to_the_member_left_to_it`): the library
sealed, `W provides Mid` with `name` answers 42, and without it the later load is refused. Back-outs
measured with a temporary switch restoring the first cut (removed): that test and
`a_provider_of_the_provider_that_does_not_implement_the_member_is_refused` fail, the other four pass.
Related groups (`wi_ck7pp wi_q2c01 wi_2ksaa wi_v69ps wi_9bkz4 wi_a3nnd wi_m8qwj wi880 wi931 wi1103
wi1109`): 327 passed, 0 failed.

The spec sentence agreed earlier says "There each provider of `Mid` must implement `name`, or the call
is refused at load"; the refusal is now at the provider's provision.

**Gate (2026-12-17), after the provision check:** `scripts/test.sh` 36 binaries, 13 654 passed, 0
failed; `scripts/families.sh` green, no verdict moved. The provision oracle: running.

**An older crash, found while checking a spec with a parameter** (not this step's):
`docs/measurements/077-s3b/opaque/wi866-crash.anthill` — `Sp2[T]` with `name(x: T)`, `Mid[T]
provides Sp2[T = T]`, `V provides Mid[T = Int64]` — panics in `check_provider_requires`
(`requires.rs`, "WI-866: the resolver's sub-goal list for `rp.Sp2` supplied by `rp.V` — produced 0
slot(s) … but `dict_layout` predicts 1 slot(s) — 1 for spec `rp.Mid`'s requires chain"). MEASURED the
same at HEAD (`1ae906acf`), at `3ffbf72dc` (2026-12-11), at `7408bbe55` (2026-12-11) and at
`de776da66` (2026-12-01).

**Spec text, change 6** (agreed 2026-12-17, "Apply as shown"): in change 5's sentences, "There each
provider of `Mid` must implement `name`, or the call is refused at load." is replaced by "Each
provider of `Mid` must then implement `name` itself, or a sort between it and `Sp` must. If none
does, the provider's `provides` is refused at load, in the same load or a later one. So `V provides
Mid`, with no `name`, is refused. `Mid` with no provider yet loads."

**Provision oracle (2026-12-17),** `ANTHILL_PROVISION_ORACLE=1 ANTHILL_TEST_OPT=2
ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p anthill-core`: 13 binaries, 12 559 passed, 0 failed;
"provision oracle OBSERVED … ON", "load recipe OBSERVED … TWO-STEP". 3 h 38 min.

**Review of the provision check (2026-12-17, `/code-review high`).** Five findings, none moving a
measured verdict. Fixed:
- a refusal could name a row the loader derived (`provides WeakOrd`, from a written `provides
  Ord`): it names the written provision (`derived_provision_origin_of`). Test
  `a_provider_reached_through_a_derived_row_is_refused_at_its_written_provision`
  (`docs/measurements/077-s3b/opaque/via-derived-row.anthill`: HEAD loads it; refused now, "DERIVED
  from its `provides fw.Ord3`"); the name it gives passes either way today, the written row being
  walked first;
- the walk ran again for every provider: it is memoized per provided sort.

Left: an opaque provider that writes the member is refused (the `SortInfo` gap); the refusal at a
provision has no source location (the variant has none); a sort reaching `Sp` only through a
witness provision (`sort Hi { provides Mid[T = Int64] }`) has its call accepted while its providers
are not walked (not measured). Related groups: 328 passed, 0 failed.

**Change 3, the text** (discussed with the user 2026-12-17). The draft replaces §5.4's "Every
`TypeValue` instance is derived". Asked on the way:
- "I can't understand words: 'A type parameter have no instance of its own'", and "what mean, that
  generic parameter is not yet a type?": the sentences say instead that a rigid type parameter has
  none made for it in the body, each caller making it and handing it in through `requires
  TypeValue[B]` (MEASURED, `tv/made/tv3-two-callers`: `tvr[Int64]()` is `Int64`, `tvr[String]()`
  `String`). The user: "so - TypeValue can't be made from rigid type parameter (but can - from
  free)". MEASURED: a free one fixed by an argument is made from what fixes it (`tv3-free`: `tva(5)`
  is `Int64`, `tva("s")` `String`); one nothing fixes is refused at the call (`tv3-unfixed`: "expected
  a type for 'B', got unconstrained"); a free part inside a type stays open (`open-tv`:
  `type_value[Option[?]]()` is `Option`).
- The user: "we should add, that typical technique if we need typevalue for complex types - require
  TypeValues of parameters, which will be filled on call site". MEASURED (`tv3-complex`):
  `optOf[X]() requires TypeValue[X] = TypeValue.type_value[Option[X]]()` at `optOf[Int64]()` is
  `Option[T = Int64]`; `duoOf[X, Y]() requires TypeValue[X], TypeValue[Y]` with
  `type_value[Duo[X, Option[Y]]]()` at `duoOf[Int64, String]()` is `Duo[A = Int64, B = Option[T =
  String]]`; with no `requires`, refused (`tv3-complex-none`); `requires TypeValue[Option[X]]`, the
  whole type, also answers (`tv3-complex-whole`), and is not the one the text names.
- The user: "About 'No provision is stored' -- it is implementation detail which can be changed":
  dropped, with "where a call needs one"; the text says what the instance is made of instead.
- The user, on "A whole ? has none: type_value[?]() is refused at load": "Why ?!!". No language
  reason: `?` leaves `T` unbound, and the call check reads an unbound spec parameter as abstract,
  as it reads a rigid one (`apply.rs`, `spec_param_binding` → `None`), asking for a `requires`.
  `Option[?]` binds `T` to a sort. An empty bracket, `type_value()`, is refused for naming no type
  at all (`open-tv-empty`). "yes": the sentence is dropped, and the next step gives a whole `?` its
  instance, as decided.

**Spec text, change 3** (agreed 2026-12-17, "apply as shown"): §5.4's "**Every `TypeValue` instance is
derived**" paragraph is replaced by "**Every `TypeValue` instance is made from its type**", the text
above with the `?` sentence dropped. `LoadError::HandWrittenTypeValue` says the same, both faces:
"every `TypeValue` instance is made from its type and none may be written … Delete the clause: every
type already has its instance." `wi_hxgxf_type_value_derivation_test::a_hand_written_provision_is_refused`
asserted "DERIVED"; it asserts the new words. The tests that read the refusal (`wi_sqzpq wi_hwd8a
wi_vnqtr wi_je2mt wi_9wvt7_review5 wi_n31xx wi_v69ps wi_hxgxf`): 290 passed, 0 failed. Left as they
are: the paragraph before it still says "a ground type, whose instance is derived" and three more
"derived"; the refusals in `typing/dict.rs` say "every `TypeValue` instance is derived".

Still to agree: §8.2's "a requirement of it passes nothing at run time" (change 4).

**Change 3, reworded** (2026-12-17). The user, on the refusal "every `TypeValue` instance is made from
its type and none may be written": "what means 'none may be written' ?!!", then "So, no TypeValue
instance can be provided". The paragraph is reworded with "provide" and "a type's `TypeValue`", not
"instance" (the vocabulary of 2026-11-22): its head is "**`TypeValue` cannot be provided: every type's
`TypeValue` is made from the type**", and it ends "A program may not provide `TypeValue`: `provides
TypeValue[…]` is a load error. A provider a program wrote could answer the wrong type. Then a reify
boundary, a `facts_of` or an error tag would go to the wrong sort, silently." The user: "yes".
`HandWrittenTypeValue`: "'tv3w.Mine' writes `provides anthill.reflect.TypeValue[…]`, but `TypeValue`
cannot be provided: every type's `TypeValue` is made from the type" (MEASURED, CLI,
`tv/made/tv3-written`); its long face adds "A provider a program wrote could answer the wrong type,
and send a reify boundary, a `facts_of` or an error tag to the wrong sort, silently. Delete the
clause." The three other `TypeValue` refusals that said "none may be written" (`typing/dict.rs`,
`LibraryInstances::{unprovided_repair, former_repair_at_call, former_repair}`) say the same now: "no
`anthill.reflect.TypeValue` can be made here, and `TypeValue` cannot be provided: every type's
`TypeValue` is made from the type, …", "… each part of which has a `TypeValue`: every type's
`TypeValue` is made from the type, …", "Pass a value whose type has a `TypeValue` at each of its
parts: …". Seven assertions followed (`wi_hxgxf` 1, `wi_n31xx` 6), and `wi_vnqtr`'s negative one,
`!contains("none may be written")`, which the new words would have passed vacuously, reads "`TypeValue`
cannot be provided". Tests (`wi_sqzpq wi_hwd8a wi_vnqtr wi_je2mt wi_9wvt7 wi_n31xx wi_v69ps wi_hxgxf
wi_ck7pp wi_m32c2`): 466 passed, 0 failed. Left as they are: the `TypePattern` arms (`TypePattern`
goes in the next step); the `SortDomain` tuple refusal, "a tuple's `SortDomain` is derived from its
components' and none may be written at a tuple type" (`load.rs`, the `SortDomain` step); and §5.4's
paragraph before this one, which still says "a ground type, whose instance is derived".

**Spec text, change 4** (agreed 2026-12-17, "Apply as shown"): §8.2, after "…and a requirement of it
passes nothing at run time.": "A requirement of it is still met at load, as every requirement is: some
sort must provide it. Over `sort Base end` and `sort Tag { requires Base; entity tag(n: Int64) }`,
`tag(n: 1)` is refused at load where nothing provides `Base`. Beside `sort BP { provides Base }`, it
is `tag(n: 1)`. So the library provides `anthill.cli.Main` with `anthill.cli.MainProvider`." MEASURED
(`req-no-op/no-provider`, `req-no-op/with-provider`): at `1ae906acf` both load and `mk()` is `tag(n:
1)`; now the first is refused, "no impl provides rq1.Base", and the second is `tag(n: 1)`. The four
`classic-mini` apps run: `12 3 1`, `6 3`, `27 12`, `2`.

**The §5.4 paragraph before change 3, measured** (2026-12-17; `docs/measurements/077-s3b/tv/claims/`).
It still says "a ground type, whose instance is derived". Each of its claims on the current build:
`answers.anthill` — `type_value[Int64]()` `Int64`; `type_value[Option]()` `Option`;
`type_value[Option[?]]()` `Option`; `type_value[Pair[A = Int64]]()` `Pair[A = Int64]`; `tyOf(none)`
`Option`; `tOf(Dictionary.instance[Mon[M = Option]]())` under `requires TypeValue[m.M]` `Option`;
`builtOver[Int64]()`, `requires TypeValue[E]` and `type_value[Option[E]]()`, `Option[T = Int64]`;
`eq(type_value[Option[Int64]](), Option[Int64])` `true`; `type_value[(Int64) -> Int64]()`
`Function[A = Int64, B = Int64, E = {}]`; `type_value[(a: Int64, b: String)]()` `(a: Int64, b:
String)`; `Dictionary.instance[TypeValue[T = Option]]()` `Dictionary(Dictionary(impl: Unwritten),
impl: Option)`. `effect-row` `{ConsoleOutput}`; `empty-row` `{}`. Refused at load:
`refused-member-no-clause` (`type_value[x.T]()` over `x: Num`, `Num requires TypeValue[T = T]`:
"`x.T` is read as a VALUE and no clause of the signature requires `TypeValue[T = x.T]`"),
`refused-member-off-binder` (a lambda's binder: "`y.T` is read as a VALUE off `y`, which is no
parameter of the operation"), `refused-arrow-at-term` and `refused-tuple-at-term` ("unresolved:
anthill.reflect.TypeValue[T = anthill.reflect.Term]"), `refused-eq-at-open-option` (`eqOf[X =
Option]()`; `eq-at-option-int`, `eqOf[X = Option[Int64]]()`, answers 1). Its last sentence's
"(above)" points nowhere above: the bracket rule it means is below ("A call of a member of a sort
that may be provided, …").

One more refusal said "none may be written", written in this step (`typing/synth.rs`, the arm for a
`TypeValue` goal no sort answers): "no impl provides {0}: its instances are made from the type, …;
none may be written". It says now "no `{0}` can be made here, and `TypeValue` cannot be provided:
every type's `TypeValue` is made from the type, for every sort but an abstract one (`sort T = ?`),
and for a parametric sort, a tuple or an arrow only where each type argument, component or part has
one". Assertions followed in `wi_n31xx` (1), `wi_411a7` (2), `wi_9wvt7_type_value_bracket` (1),
`wi_9wvt7_review5` (1, negative), `wi_5cdn5` (1); two comments that quote the old refusal as history
keep it. Tests (`wi_hxgxf wi_rydnv wi_9wvt7 wi_vnqtr wi_v69ps wi_fdj0e wi_5cz9f wi_n31xx wi_sqzpq
wi_hwd8a wi_je2mt wi_ck7pp wi_m32c2 wi_411a7 wi_64272 wi_fcmja wi_vqprp wi_5cdn5`): 598 passed, 0
failed.

**Spec text, change 7** (agreed 2026-12-17, "Apply as shown"): §5.4's paragraph before change 3 is
replaced. It opens "`TypeValue.type_value[X]()` answers the type `X`. So `type_value[Int64]()` is
`Int64`." and ends "A call with no type argument names no type, and is refused at load (below)." It
says the claims measured above in short sentences, with positional type arguments, without
"instance" or "derived", and with "(below)" where the old text said "(above)". Left for the next
step, which rewrites this section when `TypePattern` goes: *A parameter a type leaves unwritten* ("is
derived as at any sort"), the paragraph after its example ("beneath a sort's instance"), and the
bracket rule ("names the instance it is at in its bracket").

**Review 2's witness finding, measured** (2026-12-17; `docs/measurements/077-s3b/opaque/`). The finding:
where the enclosing sort reaches `Sp` only through a witness provision, its call is accepted and its
providers are never held to `name`. Its own program, `witness-finding` (`Hi provides Mid[T = Int64]`,
`Mid[T]` provides `Sp`, `W provides Hi`, `Hi.other(m: Self) = Sp.name()`): the call is REFUSED at
`1ae906acf` and now ("its provider `wf.Mid` supplies no `name` that runs"), and now `Hi`'s provision
is refused too ("'wf.Hi' provides 'wf.Sp' but backs no operation 'wf.Sp.name' … DERIVED from its
`provides wf.Mid`"). The same with `Mid provides Lo[T = Box[T = Mid]]` (`witness-way`). A witness
provision makes `Hi` the provider of `Mid` at `Int64`. It does not make `Hi` a sub-interface of `Sp`,
so the call does not run for `m`: it runs the dictionary the selection chooses, `Mid`'s, refused
where it lacks `name`. The provision check holds `Hi` to `name` because a value at the witnessed type
is an `Sp` value whose dictionary is `Hi`'s. Nothing that would die at run time loads: no change.
Where `Mid` (`witness-way-written`) writes `name`, the call is still refused at both builds, naming
`Lo`; `Sp.name[Sp = Mid]()` is refused at both ("`wr3.Mid` does not provide `wr3.Sp` — a selection
… must name a sort that declares `provides wr3.Sp[…]`", `witness-way-bracket`, `witness-way-top`).
Older, and loud.

**The WI-866 crash, read** (2026-12-17; `opaque/wi866-crash*.anthill`). `V provides Mid[T = Int64]`,
`Mid` (`sort T = ?`, `provides Sp2[T = T]`, `operation other(m: Self)`), `Sp2` with `name(x: T)`:
the load panics in `check_provider_requires` ("WI-866: the resolver's sub-goal list for `rp.Sp2`
supplied by `rp.V` — produced 0 slot(s) … but `dict_layout` predicts 1 slot(s) — 1 for spec
`rp.Mid`'s requires chain"), with `name` given a body too (`wi866-crash-body`). Without `other`
(`wi866-crash-no-op`) it is refused as it should be: "'rpa.V' provides 'rpa.Sp2' but backs no
operation 'rpa.Sp2.name'". `other(m: Self)` gives `Mid` values of its own, and
`spec_reached_through_abstract_provision` (`typing/instances.rs`, proposal 073 §2, its one caller
`dict_layout`) then lays `V`'s dictionary of `Sp2` out as `Mid`'s. Its doc comment says the route is
for a sort that provides the spec "for its carriers (`Mid provides Top[C = Self]`)"; its code checks
only that `Mid` provides `Sp2`. The resolver's side, `carrier_own_instance_goal`, takes the route
only where the goal's carrier is a sort that provides `Mid`: here the carrier is `Int64`, since `Mid`
provides `Sp2` at its member `T`, not at `Self`. So the prediction is the wider of the two. Since
`3999aab91` (2026-11-13, WI-20261105-P0QGF).

**Gate after changes 3, 4 and 7 and the reworded refusals** (2026-12-17): `scripts/test.sh`, 36
binaries, 13 655 passed, 0 failed (anthill-core at opt-level 2, shared base); `scripts/families.sh`
green, no verdict moved. The provision oracle last ran before review 2's two fixes (13 binaries, 12 559
passed, 0 failed, two-step); not rerun. A stdlib file changed (`stdlib/anthill/cli/main.anthill`,
`MainProvider`), so scaland ran: `sbt testFull`, 1 + 51 + 819 passed, 0 failed (2 skipped), as at
the last run.

**The WI-866 crash, fixed** (2026-12-17, its own commit after a1e24b93c; decided with the user, "Own
commit, next"). Two places read a sort with abstract values as answering for its carriers wherever
it provides a spec. Both now ask one question, `provides_for_its_carriers` (`typing/instances.rs`):
the spec receives on itself (`FiniteStream provides Stream[T = T, E = E]`), or the provision binds
the spec's carrier to the sort (`Mid provides Top[C = Self]`). `Mid provides Sp2[T = T]` is neither.

- The prediction (`spec_reached_through_abstract_provision`, and the member's reader
  `provides_spec_itself`, which asked the same) counts a derived row as the carrier's own unless it
  comes from a provision for its carriers (`read_at_the_carrier`). `V provides Sp2[T = Int64]`,
  derived from `V provides Mid[T = Int64]`, is `V`'s.
- The resolver (`carrier_own_instance_goal`) takes the own-instance route only for a provision for
  its carriers. Without this, `Sp2[T = V]` was answered by `V`'s `Mid[T = Int64]` (traced at the
  typing of `Sp2.name(v)`), and a dictionary built there was laid out as `Mid`'s where the
  prediction now says `Sp2`'s.

Measured with the CLI (`docs/measurements/077-s3b/wi866/`), at a1e24b93c and with the fix:

| program | a1e24b93c | fixed |
|---|---|---|
| `opaque/wi866-crash` (`V` backs no `name`) | panics at load | refused, "'rp.V' provides 'rp.Sp2' but backs no operation 'rp.Sp2.name'", as its twin without `other` is |
| `opaque/wi866-crash-body` (a default `name`) | panics at load | loads |
| `answers`: `direct()`, `throughMid()`, `otherOf()` | panics at load | 6, 108, 0 |
| `witness` (`Mid` writes `name`, requires `Tag`): `atInt()`, `atV()` | panics at load | 1050, 1050 |
| `witness-by-slot`: `atInt()`, `atV()` | panics at load | 60, 70 |
| `witness-dict`: `viaDictAtV()` | panics at load | 70 |
| `witness-dict`: `viaDictAtInt()` | panics at load | fails at run time (below) |
| `route-self` (`C = Self`): `probe()` | 70 | 70 |

With the resolver's check alone backed out, `viaDictAtV()` fails at run time: "dispatching dict for
`w866d.Mid.name` has arity 1 but its requires chain wants 0 slot(s)". With the member's reader alone
backed out, every value is the same.

**Older, not fixed here:** `viaDictAtInt()` builds `Dictionary.instance[Sp2[T = Int64]]()` from `V`'s
derived row, laid out as `Sp2`'s, and its `name` is `Mid.name`, which reads `Mid`'s `requires Sz[T]`:
"dispatch of `w866d.Sp2.name` landed on `w866d.Mid.name`, whose parent `w866d.Mid` is neither the
spec nor the provider of the dictionary … so its 1 requirement slot(s) cannot be filled". The same at
a1e24b93c with `Mid` an ordinary sort (`witness-dict-plain`, no `other`): 60, 70, 70 and this
failure. So with the fix a sort with abstract values that provides a spec at its own parameter
behaves as an ordinary sort does. A row derived through a provision whose sort writes the spec's
members does not carry that sort's requirements (WI-1109's derivation), an older question.

Tests: `wi_p0qgf_provision_at_a_parameter_test` (6). Back-outs: the whole fix, and the prediction's
reading alone, fail 4 at load with the WI-866 panic; the resolver's check alone fails
`a_dictionary_at_the_carriers_type_is_the_sorts_own`; the member's reader alone fails none. The two
controls pass in each. The neighbouring tests (wi1109–1111, wi210, wi224, wi325, wi411, wi474, wi614,
wi714, wi841, wi866, the p0qgf, c6gk8, 2ksaa, n3w68, zpetz, v69ps files): 527 passed, 0 failed.
Reviewed (`/code-review high`): five findings, four fixed (two doc sentences, the twin asserted,
a stray patch file), the older failure above left.

**The derived row's member, fixed** (2026-12-17, after merging origin/main at d74e1392a; the user,
"fix", for the older failure above). Kernel-language §5.1 (WI-20261217-R4G9V, upstream): `S provides
X` gives `X` at the types where `S` holds, and an operation `S` writes for `X` is `X`'s operation
there. `Mid provides Sp2[T = T]` beside `Mid.name(x: T) = Sz[T = T].tagOf() + 50`, with `Mid
requires Sz[T]`, gives `V`, which provides `Mid[T = Int64]`, the derived row `V provides Sp2[T =
Int64]` (WI-1109), and `name` there is `Mid.name`. The derived row was read as a provision `V` wrote
with nothing in it, and two things followed from that, one of them silent:

- Where `Sp2.name` has a default body, both routes ran it. `Sp2.name(3)` answered 1, where without
  `V` it answers 60. So adding a carrier of `Mid` that says nothing about `name` changed the answer.
- Where it has none, the supplier walk landed on `Mid.name` only through `V`'s short-name table
  (`V` inherits it by name; WI-20261216-70TBJ's "a provider inherits nothing by name" removes
  that read). The typer's route built `Mid.name`'s frame itself and answered 60. A dispatch through `V`'s
  dictionary had no slot for `Mid`'s `requires`, and failed at run time (the `viaDictAtInt()` failure
  above).

Two changes, reading one helper:

- The walk (`resolve_op_target_at`), where the provider supplies nothing itself, answers the member
  the derivation supplies (`member_of_the_derivation`, `typing/call_class.rs`): the member of that
  name the forwarding spec writes, before the spec's default and before what the provider's table
  inherits. A forwarding spec that writes none, but whose own row of the spec is derived in turn,
  passes on what that row supplies: `V provides Top[T = Int64]`, `Top provides Mid2[T = T]`, `Mid2
  provides Sp2[T = T]` with `Mid2.name` gives `Top` its own derived row of `Sp2`, and `V`'s is
  derived through `Top`'s. A derived row is made from rows of an earlier round, so the walk back
  ends. A carrier's own member, binding or witness still answers first.
- The layout (`bound_member_requirements_of_row`, through `derived_members_of_row` in
  `typing/requires.rs`) lays out that member's frame in the derived row's dictionary, as it lays out
  a bound member's, where the walk takes it. Both the resolver's sub-goals and the WI-866
  prediction read this layout, so they agree.

Measured with the CLI (`docs/measurements/077-s3b/derived-member/`, and `wi866/witness-dict*`). The
first column is the merge without the fix. The rows not measured there are read from the test
file's whole back-out, which builds the same programs:

| program | call | before | fixed |
|---|---|---|---|
| `defaulted` (`Sp2.name = 1`) | `atInt()`, `viaDictAtInt()` | 1, 1 | 60, 60 |
| `bodyless` | `atInt()`, `viaDictAtInt()` | 60, fails at run time | 60, 60 |
| `wi866/witness-dict`, `witness-dict-plain` | `viaDictAtInt()` | fails at run time | 60 |
| `wi866/witness-dict`, `witness-dict-plain` | `atInt()`, `atV()`, `viaDictAtV()` | 60, 70, 70 | 60, 70, 70 |
| `hop` (two hops, a default) | `atInt()`, `viaDictAtInt()` | 1, 1 | 60, 60 |
| `defaulted-noV` (control: no `V`) | `atInt()`, `viaDictAtInt()` | 60, 60 | 60, 60 |
| `own` (control: `V` writes `name = x * 2`) | `atInt()`, `viaDictAtInt()` | 6, 6 | 6, 6 |
| `abstract` (`Mid.other` has no body: R4G9V's conditioned provision, no derived row) | `atInt()`, `viaDictAtInt()` | not measured | 60, 60 |
| `two` (`V` provides `Mid` at `Int64` and at `String`, a default) | load | loads, both calls 1 | refused at load (below) |
| `two-bodyless` | `atInt()`, `atStr()`; through either dictionary | 60, 80; fails at run time | the same |
| `two-written` (`V` binds `name = Mid.name` at both types) | the same | not measured | 60, 80; fails at run time |

**A carrier at two types, left as it is.** A dictionary's layout is keyed by its provider and its
spec, and holds one frame for a member, so a provider that provides a spec at two applications gets
no frame laid out for a member of a third sort (`provider_dispatch_layout`'s one-row condition). The
two frames differ, `Sz[T = Int64]` and `Sz[T = String]`. This is older than the fix: with `name`
bound by hand at both types (`two-written`) the typer's route answers 60 and 80, and a dispatch
through either dictionary fails at run time, as it does for the derived rows with no default
(`two-bodyless`). With a default, the typer now refuses the call at load, by the refusal that was
written for this case (`defaulted_call_target`: "a call of `Sp2.name` that no dictionary can answer:
`Mid.name`, which `V` supplies for it, reads the requirements of `Mid`, and a dictionary of `Sp2`
at `V` carries no slot for them"). Before, it ran the default and answered 1. Laying out a member's
frame for each application the dictionary carries (its `at`, WI-20261122-CXR5B) would answer all
of these. Filed (the user, 2026-12-18) as WI-20261218-S7SQQ.

**Found by the review, fixed.** A member the derivation supplies runs at the provider's own row
of the member's sort. Read off the member's signature alone, a parameter of that sort the signature
does not mention was left open. `Mid requires Sz[T = U]`, with `U` in no signature of `Mid.name`
and `V provides Mid[T = Int64, U = String]`, was refused at load ("… names `Mid.U` — a parameter of
the member's sort that its signature does not fix at this provision"). Now the layout reads it at
`V`'s row of `Mid`, `U = String`, and both routes answer 80 (`derived-member/unfixed.anthill`).
The review also asked whether a forwarding spec that redeclares the operation with no body would
be taken as its member. It cannot be reached: `hop-shadow.anthill`, where `Top` redeclares `name`,
is refused at `V provides Top` ("backs no operation `Top.name`"), before any dispatch.

Tests: `wi1109_derived_row_member_test` (8). Back-outs, each measured with the file through a
temporary switch, removed:
- the whole fix fails 4: `atInt()` 1 for the defaulted and the two-hop programs, the two-type
  program loads clean, and the body-less dispatch through the dictionary fails at run time;
- the walk alone fails the first three of those, the same way;
- the layout alone fails 3: the typer refuses the defaulted and two-hop programs at load ("no
  dictionary can answer"), and the body-less dispatch fails at run time;
- the walk back through a derived forwarding alone fails the two-hop program, `atInt()` 1.
- the parameters read at the carrier's row alone: `unfixed` is refused at load, as above.
The three controls (`own`, no `V`, the two-type typer route) pass in each.
`wi_p0qgf_provision_at_a_parameter_test`: 6 of 6.

Reviewed (`/code-review high`): six findings. Fixed: the parameter read at the carrier's row (above)
and three comments. No change needed: the redeclared member, which is refused at load. Left: a scan
of the provider's rows on a dispatch that finds no supplier, not measured as a cost. Gate, on the
merge of origin/main at d74e1392a (MEASURED 2026-12-17): `scripts/test.sh` 13 693 passed, 0 failed,
26 ignored, 36 binaries (13 685 on the merge alone, and the 8 new); `scripts/families.sh` green, no
verdict moved; the provision oracle (`ANTHILL_PROVISION_ORACLE=1`, `anthill-core`), on the shared
base and under `ANTHILL_TEST_TWO_STEP_LOAD=1`, 12 597 passed, 0 failed each, the oracle observed ON.
No stdlib file changed.

**A diamond of derived provisions, fixed** (2026-12-18; the user, "About diamond - yes, can fix
online", after asking whether the two-type gap was diamond inheritance; it is not: there each type
has one answer). `Mid1` and `Mid2` each `provides Sp2[T = T]` and write a `name` of their own
(60 and 510 at `Int64`); `V provides Mid1[T = Int64]` and `V provides Mid2[T = Int64]`. The
derivation gives `V` one provision of `Sp2[T = Int64]`, reached through both. Kernel-language
§8.7, Instance coherence: "Two routes to `A[X]` agree unless a call site deliberately says
otherwise".

The derivation (`forwarded_rows_to_derive`) kept the route it met first: the second `provides`
found the first one's row pending, or already asserted, and was skipped. So the order the two
`provides` are written in chose the member, silently. Measured with the CLI
(`docs/measurements/077-s3b/derived-member/diamond*.anthill`), `Sp2.name(3)` and the dispatch
through `Dictionary.instance[Sp2[T = Int64]]()`:

| program | f0dca7791 | 7b4d8592b | fixed |
|---|---|---|---|
| `diamond` (a default), `Mid1` written first | 1, 1 | 60, 60 | refused at load |
| `diamond-swapped`, `Mid2` first | 1, 1 | 510, 510 | refused at load |
| `diamond-bodyless`, either order | 60 or 510; the dictionary call panics | 60 or 510 | refused at load |
| `diamond-hop` (`V provides Top`, `Top provides Mid2[T = T]`) | not measured | not measured | refused at load |
| `diamond-dict-only` (no call by name) | not measured | not measured | refused at load, at `Dictionary.instance` |
| `diamond-silent` (`Mid2` writes no `name`), either order | not measured | 60, or 1 with `Mid2` first (the test's back-out) | 60, 60 |
| `diamond-shared` (`Left`, `Right` → `Base`, which writes `name`) | 1, 1; with no default, 60 and a panic through the dictionary | 60, 60 | 60, 60 |
| `diamond-own` (`V` writes `name(x: Int64) = x * 2`) | 6, 6 | 6, 6 | 6, 6 |
| `diamond-noV` (`Mid1`, `Mid2`, no `V`) | — | refused at `Dictionary.instance`: "ambiguous among providers" | the same |

The refusal: "a call of `dd.Sp2.name` that no dictionary can answer: `dd.V` provides
`dd.Sp2[T = Int64]` through `dd.Mid1` and through `dd.Mid2`, and they write `name` differently
(`dd.Mid1.name` through `dd.Mid1`, `dd.Mid2.name` through `dd.Mid2`). Two routes to one provision
must agree: write `name` on `dd.V`, which answers before them".

What changed:
- The derivation keeps every route (`KnowledgeBase::derived_provision_routes_of`; the first is
  still `derived_provision_origin_of`, which names the row's provenance). A route found in the
  same round is recorded on the pending row; one found in a later round, on the asserted row.
  A row the carrier wrote itself has no route.
- The walk (`member_of_the_derivation`) reads each route: the member its spec writes, or what
  that spec's own derived row supplies. Two different members are `ProviderSupplyRefusal::Routes`,
  raised at load where the call is typed (`TypeError::DictionaryCannotAnswer`) and at run time
  where a dispatch meets it. One member through two routes answers.
- The dictionary build (`instance_supplier_tie`) asks every operation of a spec whose provision
  is reached through two routes, not only the bound ones, so `Dictionary.instance` is refused at
  load. Its message (`build_spec_dictionary_in`) now says the tie's sentence; before, a tie there
  read "no dictionary this scope can build or hold", for two suppliers too.

A route that writes nothing does not contradict one that writes `name` (`diamond-silent`): the
spec's default is what a provision answers where no member is written, and one is. That is
decided here, and is not in the spec text.

**Found on the way, not fixed:** without `V`, `Mid1` and `Mid2` both provide `Sp2` at `Int64`.
`Dictionary.instance[Sp2[T = Int64]]()` is refused as ambiguous between them, but `Sp2.name(3)`
alone (no `Dictionary.instance` call in the file) answers 1, the default
(`diamond-noV` with its dictionary call removed, MEASURED 2026-12-18).

Tests: `wi1109_derived_row_diamond_test` (7). Back-outs, each measured with the file through a
temporary switch, removed: the routes the derivation keeps, and the walk reading the first route
alone, fail five each (four load clean, and the silent route answers 1); the check at the
dictionary build fails `the_dictionary_of_a_diamond_is_refused_where_it_is_built` (loads clean),
and so does its sentence (no route named). The two controls (`routes_to_one_member_answer_it`,
`the_carriers_own_member_settles_a_diamond`) pass in each. The run-time face
(`EvalError::dispatch_refused`) is not driven by a test: every diamond program is refused at load
first.

Reviewed (`/code-review high`, 2026-12-18): five findings. Fixed: two in comments and this record.
Left: the silent route's rule and the no-`V` call by name (both above, for the user), and the
sentence's fallback where no spec is known, which `per_application_supply` shares. Gate, on 7b4d8592b (MEASURED 2026-12-18): scripts/test.sh 13 700 / 0 / 26, 36 binaries (13 693 + the 7 new); scripts/families.sh green, no verdict moved; the provision oracle on the shared base and two-step, 12 604 / 0 each, observed ON. No stdlib file changed.

### One spec, `TypeValue` — the plan (2026-12-18)

The step decided on 2026-12-17 ("Yes, remove TypePattern"). MEASURED at e3415920c, the debug CLI
(`docs/measurements/077-s3b/one-tv/`):

| program | today |
|---|---|
| `boom` (`tv/made/`): `type_value[Boom[String]]()`, `type_value[Boom]()` | `Boom[Reason = String]`, `Boom` |
| `boom`: `TypePattern.admits[Boom](Boom[String])`, `[Boom](Boom[Int64])`, `[Boom[String]](Boom[String])`, `[Boom[String]](Boom[Int64])` | true, true, true, false |
| `reraise`: a caught `Boom` (`Error.reify[T1 = Boom]`), its reason a type not known, raised again | loads; a boundary at `Boom[Reason = String]` lets it pass, one at `Boom` catches it |
| `term-raise`: `type_value[Term]()`; `Error.raise(t)` over `t: Term` | both refused at load ("no `TypeValue` can be made") |
| `whole-open`: `type_value[?]()` | refused: "expected `requires TypeValue[…]` covering abstract type parameter" |
| `whole-open`: `tvr[B = ?]()`, `Error.reify[T1 = ?](lambda () -> 0)` | refused: "expected a type for 'B', got unconstrained — use `tvr[B = …](…)`" |
| `tv/made/tv3-unfixed`: `tvr()` | refused, the same |

**What the code holds.** `TypePattern` is read in four places: the stdlib (`reflect.anthill`,
`TypePattern` and `TypeValuePattern`; `effects.anthill`, `Error.reify requires TypePattern[T = T1]`),
the run time (`enter_reify_boundary` takes the `TypePattern` dictionary and dispatches its `admits`),
the typer, and the refusals of a written row. In the typer:
- `slots.rs`: a call of an op that `requires TypePattern[T = X]` is a BOUNDARY. Its `X` is read off what
  the thunk raises, at the least type that admits every label (`fix_boundary_patterns`: `Boom` over
  `Boom[Reason = String]` and `Boom[Reason = Int64]`, `?` over a bare `Error`). A slot of `X` the call
  leaves open is closed there, as a type not known (`open_pattern_slots`), so a later use of the result
  does not narrow it (`wi_bdvyw::a_brackets_open_slot_is_closed_at_the_call`: left open, the reason is
  read as a `String` and the run dies on an `Int64`).
- `synth.rs`: `TypeValue` at such a closed slot is answered by the slot itself, but only beneath a
  `TypePattern` goal (`open_slot_beneath_pattern`); a `TypePattern` goal that leaves a slot out is
  opened (`pattern_goal_opened`).
The typer's discharge of an `Error` label does not read `TypePattern`: it reads the callback's
declared `Error[X]` label (`effects.rs`, `error_labels_discharged`).

**Two kinds of open part stay two.** A part inference leaves free, or a sort's parameter left
unwritten, is answered UNWRITTEN (074 H5): `type_value[Option]()` is `Option`, and `type_admits`
admits it on either side, since the value is of every such type (`none`). A slot a boundary closes is
a type NOT KNOWN: `type_admits` admits it only where the pattern is open there. That is what keeps
`reraise` sound: the raise again carries `Boom[Reason = ?]`, and `Boom[Reason = String]` does not
catch a reason that was an `Int64`. So the step does not merge them. It removes `TypePattern`, and
`TypeValue` answers at a closed slot wherever it is asked.

**The plan.**
1. `SortInfo` for every sort, an opaque one included (the user, 2026-12-17: "SortInfo should show all
   sorts"). Then `Term`, `Symbol`, `FactRef`, `SourceId`, `NodeOccurrence`, `ConstraintId` and `Type`
   get a `TypeValue`, and `term-raise` loads. It also lets the operation table see an opaque sort's
   own operations (`opaque/opaque-implements`, "Left" above). The 13 tests that pin the refusal at
   `Term` move.
2. `TypePattern` and `TypeValuePattern` removed. `Error.reify requires TypeValue[T = T1]`; a generic
   boundary writes `requires TypeValue[T = P]`. The run time reads the dictionary's `type_value()` and
   asks `type_admits`, as a host raise point already does (`effects.rs`, `raise_point_admits`). A
   boundary is still told by its signature: a `requires TypeValue[T = X]` whose `X` a callback's
   declared `Error` label names. `TypeValue` at a closed slot is answered everywhere. A program's
   `TypePattern.admits[T = X](t)` is written `type_admits(X, t)`.
3. A whole `?` (the question below).
4. §5.4's text: `TypePattern`'s paragraph goes; `TypeValue`'s says what a part left open is; §5.5's
   `Error.reify` paragraph reads `TypeValue`. Shown to the user before it is applied.

**Decided: a type nothing says is `?` where its `TypeValue` is needed** (the user, 2026-12-18). Asked
whether `tvr[B = ?]()` and `tvr()` differ: they do not, as a `Type` or to the typer (a `?` in a bracket
leaves the type to the arguments, as no bracket does). The user: "we should [not] have rules which
reflect heuristic. It should be technical and deterministic … add extra complexity - better not",
then "All answer ?". So `TypeValue.type_value[?]()`, `tvr[B = ?]()` and `tvr()` each answer `?`, the
type not known, and `Error.reify(lambda () -> 0)` loads at `T1 = ?`. Where no `TypeValue` is needed,
a type nothing says is refused as before (WI-270).

### One spec, `TypeValue` — built (2026-12-18)

**What changed.**
1. Every sort has a `SortInfo`, an opaque one included (`kb/load.rs`): kind "abstract", no
   constructor, no parameter. So an opaque sort (`sort Term = ?` in a namespace) has a `TypeValue`,
   and its own operations are in its operation table.
2. `TypePattern` and `TypeValuePattern` are gone (`reflect.anthill`). `Error.reify` requires
   `TypeValue[T = T1]` (`effects.anthill`). The boundary reads the type its `TypeValue` evidence
   names and asks `type_pattern_admits`, the test a host raise point asks (`eval/eval.rs`,
   `enter_reify_boundary`, `boundary_admits`). It dispatched `TypePattern.admits` before.
   `TypeValue` at an open slot is answered wherever it is asked (`synth.rs`,
   `open_slot_type_value`), where it was answered only beneath a `TypePattern` goal. The refusal of
   a written `provides TypePattern[…]` (`LoadError::HandWrittenTypePattern`) went with the spec. A
   written `provides TypeValue[…]` is refused as before.
3. In an operation body, a type a `TypeValue` is needed of, which nothing says, is `?`
   (`slots.rs`, `open_types_a_type_value_needs`, called from `check_apply_call` after the call's
   own inference and its defaults).

**Measured, the `anthill` CLI** (`docs/measurements/077-s3b/one-tv/`), at e3415920c and now. The
CLI shows the type not known as `!?`.

| program | e3415920c | now |
|---|---|---|
| `term-raise`: `type_value[Term]()`; `Error.raise(t)` over `t: Term` | both refused at load | loads |
| `whole-open`: `type_value[?]()`, `tvr[B = ?]()`, `Error.reify[T1 = ?](lambda () -> 0)` | three refusals | loads |
| `not-known`: `type_value[?]()`, `tvr[B = ?]()`, `tvr()`, `Holder.tv(0)`, each in an operation, read from a rule | five refusals, the file not loaded | `!?` each |
| `not-known`: `tvr[B = Int64]()`; `Error.reify(lambda () -> 7)` | (the file not loaded) | `Int64`; 7 |
| `rule-body`: `?x <=> tvr()`; `Error.reify(lambda () -> pure(1), ?r)`, in rule bodies | refused at load, "nothing in the clause determines which … instance it means" | the same, naming `TypeValue` where it named `TypePattern` |
| `reraise`: a caught `Boom` raised again | loads | loads |

`reraise`'s value, "caught at Boom", is the row
`wi_v69ps_s3b_type_not_known_test::a_payload_caught_at_a_pattern_is_raised_again_at_the_type_it_was_caught_at`.
`TypeValue` is now both the type a raise carries and the pattern a boundary asks. The two
readings of `?` stay apart: a pattern's `?` admits every type there, and a carried type's `?` is
admitted only by a pattern's.

**What the `?` rule leaves free.** A first version bound every free type a `TypeValue` clause
names. Two tests broke, and each is now a case the rule leaves alone:
- A parameter of the callee's sort that the call's result holds. `Bx.mk()` in `if c then
  Bx.mk() else fill(Bx.mk())` was refused, "expected Bx[T = ?], got Bx[T = Int64]"
  (`held_call_slot_said_test`). The call waits, and the other arm says `Int64`.
- A boundary over a callback whose effect row has a tail. `g[R](f: () -> Int64 @ {R})` with
  `Error.reify(f)` loaded at `?`, where e3415920c refused it. A boundary at `?` would catch
  what the row leaves to `g`'s caller. It is refused as before, with `[T1 = ?]` written too.

**A rule body says its types itself.** Three versions were measured:
1. The rule run in rule bodies too. `raiseEither(?p, ?n)` had its `P` bound to `?`, where the
   value of `?p` says it. The generic catcher cited from a rule loaded, its pattern `?`
   (`wi_9wvt7_reify_rule_body_test::a_generic_catcher_cited_from_a_rule_is_refused_at_load`).
2. The rule skipping a type held by the rule variables handed to the call. Those tests passed
   again. But `rule pureThunk(?r) :- Error.reify(lambda () -> pure(1), ?r)` loaded, and its
   column was refused where a goal cites it, "nothing fixes its `E`". The clause's own typing
   (`opened_for_the_clause`) reads the `?` as an unknown foreign to the clause, and reads the call
   at its declared result.
3. That reader told the `?` is no unknown. `pureThunk` answered `ok(value: 2)`. But two programs
   that loaded at e3415920c were refused, "expected Result[E = Shape[T = ?], T = Int64], got
   Result[E = Shape[T = ?], T = Int64] … two different unknowns"
   (`a_spec_as_the_payload_is_caught_in_a_rule_body`,
   `a_rule_body_boundary_infers_a_tuple_pattern`). The boundary's inference makes its own `?`
   for a part the labels leave open, before the clause's type is read.

So the rule is an operation body's. A clause's calls take their dictionaries from the clause's
values when it runs. A type nothing in the clause says has no value to take one from, and the
rule-body gate refuses it at load, as at e3415920c
(`wi_v69ps_s3b_type_not_known_test::a_rule_body_says_its_types_itself`).

**Older, found on the way, not changed.**
- `rule viaHolder(?x) :- ?x <=> Holder.tv(0)`, where `Holder.tv` requires `TypeValue` at its
  sort's `V`, loads. Its query panics, "requirement param `__req_typevalue` not bound in caller
  frame". The same at e3415920c. The rule-body gate does not refuse a requirement an operation
  writes at a parameter of its sort that nothing in the clause fixes. In an operation body the
  call was refused at e3415920c, and is `?` now.
- `operation bareRaise() -> Int64 effects {Error} = 1` with `rule bareThunk(?r) :-
  Error.reify(lambda () -> bareRaise(), ?r)` loads, and a query of `bareThunk` is refused, "the
  type of `bareThunk`'s column `_1` is left open at this goal … nothing fixes its `E`". The same
  at e3415920c.
- `TypeValue.type_value()`, with no bracket, is refused at load, "a call of
  `anthill.reflect.TypeValue.type_value` that names no instance of `anthill.reflect.TypeValue`".
  The same at e3415920c. It is the bracket-less rule's (`receiver_less_call_names_no_instance`,
  decided 2026-10-17), which runs before the `?` rule. `TypeValue.type_value[?]()` answers `?`.

**Tests moved.** A test that pinned a refusal at `Term` moved to `s.V`, the slot a parameter's
type leaves unwritten (`sort Src { sort V = ?; entity src(v: V) }`, `s: Src`), which has no
`TypeValue`. Beside it a row over `Term` now drives `Term`'s `TypeValue`. Replaced:
`evidence_that_names_no_payload_sort_is_refused` by
`a_boundary_over_a_thunk_that_raises_nothing_answers_at_the_type_not_known`;
`a_part_with_no_instance_beside_the_callers_parameter_is_its_refusal` by
`a_part_beside_the_callers_parameter_leaves_the_clause_as_what_the_call_lacks`;
`a_raised_term_is_refused_at_load` by `a_raised_term_is_caught_at_its_type`. Deleted:
`a_forged_admits_beside_the_one_row_is_refused_at_load`, since `TypePattern`'s written row is
gone. New: `a_component_of_an_opaque_sort_has_an_instance`, and the file
`wi_v69ps_s3b_type_not_known_test.rs`.

### Back-outs (MEASURED 2026-12-18)

Temporary switches in `open_types_a_type_value_needs` and at its call, removed after. A
selected run over the 24 files around the change, 375 tests; with the change, 375 / 0.

| backed out | fail |
|---|---|
| the rule binding nothing | 4: `a_type_value_nothing_says_is_the_type_not_known`, `a_boundary_over_a_closed_row_catches_at_the_type_not_known`, `wi_sqzpq …::a_parameter_left_unbound_is_the_type_not_known`, `wi_9wvt7_error_reify …::a_boundary_over_a_thunk_that_raises_nothing_answers_at_the_type_not_known` |
| a parameter of the callee's sort that the result holds, bound too | 1: `held_call_slot_said_test::a_type_value_an_arm_leaves_open_is_answered_at_the_join` |
| a boundary over an open row, bound too | 1: `a_boundary_over_an_open_row_is_refused` |
| the rule run in a rule body too | 3: `a_rule_body_says_its_types_itself`, `wi_9wvt7_reify_rule_body …::an_unfilled_pattern_slot_is_refused_where_it_is_written`, `…::a_generic_catcher_cited_from_a_rule_is_refused_at_load` |

### The review (/code-review high, 2026-12-18)

Six findings. Two fixed, with a row each; the rest left, for the user or as they are.
- Fixed: a generic boundary written `requires TypeValue[P]` was no boundary, where `requires
  TypeValue[T = P]` is one (`pattern_vars` read the named spelling alone). Its call over two
  `Boom` labels was refused; it answers 9 now, as the named spelling does
  (`a_generic_boundary_is_told_by_either_spelling_of_its_clause`).
- Fixed: the open-row case read every callback's row. Now it reads only a callback whose declared
  row holds a label the boundary catches by. `catch2[P, R](f: () -> Int64 @ {Error[P]}, g: () ->
  Int64 @ {R})`, handed a thunk that raises nothing as `f`, answers 8; e3415920c refused it
  (`another_callbacks_open_row_leaves_the_boundary_at_the_type_not_known`).
- Left, for the user: an operation's OWN type parameter that its result holds is made `?` at
  once. `tyOf(if c then mk() else some(5))`, over `mk[B]() -> Option[T = B] requires
  TypeValue[B]`, is refused, "expected Option[T = ?], got Option[T = Int64]". The other arm says
  `Int64`. At e3415920c it was refused too, "expected a type for 'B', got unconstrained". A sort's
  parameter waits for the join (`HeldCall`); an own parameter is refused before any call is held
  (WI-270), so making it wait is a change to the held-call path.
- Left, for the user: `TypeValue.type_value()` with no bracket (above, "Older").
- Older, left: the rule-body `Holder.tv(0)` panic (above, "Older").
- Left as it is: the boundary no longer checks which provider its evidence came from. A sort's own
  dictionary would be read as that sort's type. No entry hands one since the untyped host entry
  went (WI-20261113-S4D63).

### The gate (MEASURED 2026-12-18)

`scripts/test.sh`: 13 705 / 0 / 26, 36 binaries. `ANTHILL_TEST_OPT=2 scripts/test.sh -p
anthill-core`, before the review's two fixes: 12 607 / 0. `scripts/families.sh` green, no verdict
moved. scaland `sbt testFull`: 872, 0 failed (`BootstrapTest` parses `effects.anthill`). Not run:
the node-carrier control, which has 29 older failures of its own (carried, not this step's).

### The spec text (applied 2026-12-18, "Apply as shown")

kernel-language.md, in these places:
- §5.4, `TypeValue` cannot be provided. A free parameter nothing fixes is `?`, the type not known,
  in an operation body; a rule body refuses the call at load. `sort Term = ?` written directly in
  a namespace is the exception: there `?` does not mean the type not known, and the line declares
  an opaque sort, which has a `TypeValue`: `type_value[Term]()` is `Term`. The examples of a type
  with no `TypeValue` moved from `Term` to `s.V`.
- §5.4, a new paragraph: a type a `TypeValue` is needed of, which nothing says, is `?`. Two types
  are not made `?`: a parameter of the callee's sort that the result holds, and a boundary's
  pattern over a callback whose effect row has a tail. A rule body says its types itself. H5's
  sentence follows it.
- §5.4, the pattern paragraph: a `TypeValue` is also a pattern; `TypePattern` and its one row are
  gone; the test is `anthill.reflect.type_admits`.
- §5.7, `Error.reify`: `requires TypeValue[T = T1]`; over a thunk that raises no `Error` label it
  is `?` in an operation body where the row has no tail, and refused over a row with a tail. The
  raise paragraph names a type parameter or an unwritten slot as the type with no `TypeValue`.
- §8.7, the rule-body reify paragraph, its last sentence, and the `ErrorTag` history.
- §5.3, the `SortDomain` line: `(Term) -> Int64` has none since `Term` has none.
- §5.2, the unspecified sort: inside a sort body a type parameter; directly in a namespace the
  exception, an opaque sort (proposal 074 §2). *Not yet:* an opaque sort has no declaration of
  its own. The user, 2026-12-18: "we can say exception (? in namespace, which is now opaque). I
  think later we change syntax to have opaque own declaration". No ticket filed for the syntax.
- §8.7, namespaces, and §5.1, where a provision is written: two sentences that said `sort T = ?`
  never stands directly in a namespace, or called it an alias. Both were older than this step:
  the loader has read it as an opaque sort since proposal 074 §2.

### One domain per sort, made at the call — built (2026-12-18)

The step decided 2026-12-16 ("One domain per sort"; "`SortDomain` made at the call, a written one
first — analysis", above).

**What changed.**
1. A domain written for one type of its sort only is refused at load
   (`LoadError::SortDomainOffItsCarrier`, `DomainOffItsCarrier::OneTypeOnly`;
   `typing::sort_domain_off_its_carrier`, `binds_its_own_parameters`). A binding is the sort's own
   type where each parameter is bound to itself, by name (`Inside[T = T]`) or by position
   (`Inside[T]`), or left out. A parameter left out (`Inside`, `Inside[T = ?]`) passes this check,
   but the provision then does not say that the `T` its condition `SortDomain[T = T]` reads is
   the type's: it is refused at load anyway, "`Inside` provides `SortDomain`, which requires
   `Fillable`, but `Inside` does not provide `Fillable`", and at each call, "provides it but
   leaves `T` open" (MEASURED 2026-12-18; `Inside[T = T]`, `Inside[T]` and `SortDomain[Inside[T]]
   :- SortDomain[T]` load and count 2 at `Colour` and at `Bool`). The refusal names the own type to write it for: "Write it for
   `Inside[T = T]`, with a condition `SortDomain[T = P]` for each parameter `P` its `fill` reads;
   or delete this clause, and the sort has the domain its constructors make". `Duo[A = A, B = A]`
   is refused too; its own type is `Duo[A = A, B = B]`.
2. A sort's `SortDomain` and `Fillable` are made at the call where the sort writes no provision of
   them (`typing::domain_made_at_the_call`). The provider search builds them before it asks any
   provision (`synth::sort_domain_instance`, beside `sort_type_value_instance`): the sort, holding
   `SortDomain`'s own chain, the sort's `requires`, and the `SortDomain` of each parameter its
   domain reads (`typing::made_domain_conditions`), each slot found as a stored row's was
   (`resolve_dictionary_slot`). The layout reads the same conditions (`provision_layout_key`,
   `provider_dict_chain`), so `sort_domain_derive`'s layout check holds unchanged.
3. No row of either is stored. `sort_domain_derive::run` keeps only its layout check;
   `eq_derive::assert_derived_provision` had no other caller and went.
4. An arrow is read as its `Function` application, and `Nothing` as its sort
   (`synth::domain_sort_of`), as `TypeValue`'s builder reads them. `Function`'s stored row had
   matched an arrow.
5. The dispatch gate (`carrier::resolve_at_goal`, `synth::instance_built_by_the_resolver`) does NOT
   count a made domain. It was added, and backed out failed nothing: the gate is asked of an
   operation's call, and neither `SortDomain` nor `Fillable` declares an operation. It went; the
   gate's doc says why.
6. Tests: `common::sort_provisions_outside_domain` went. No domain row is derived, so a row of it
   in a listing is one a fixture wrote.
7. A value of a sort with a domain is a `SortDomain` value, as with the rows stored. `SortDomain`
   has no dictionary, so a value typed at it is a value of one of its providers. The readers that
   ask whether a sort provides a spec (`sort_provides`), and at which binding
   (`provider_spec_view_bindings`), read the made provision where no row stands
   (`typing::made_domain_view`): `T` at the sort's own type, `S[P = P, …]`, which the domain entry
   now holds (`SortDomainEntry::own_type`, built as the stored row's head was). Found by probing
   after the suite passed: no test held it.
8. Where `SortDomain` or `Fillable` has any provider (`spec_has_any_providers`), a sort with a
   domain counts: the stored rows made it true wherever any sort had a domain.
9. The layout caches are cleared once the domains are recorded (`load_phase_inner`, after
   `derive_sort_domains`): the made layout reads `kb.sort_domains`. The pass that stored the rows
   cleared them before.

**A value where a `SortDomain` is expected** (`docs/measurements/077-s3b/sd/value.anthill`,
`value-ret.anthill`; the debug CLI's `check`):

| spelling | rows stored | made, before item 7 | made |
|---|---|---|---|
| `f(red)`, `f(x: SortDomain)` | loads | refused: "expected SortDomain, got Colour" | loads |
| `fC(red)`, `fC(x: SortDomain[T = Colour])` | loads | refused | loads |
| `fW(wrap(v: red))`, `fW(x: SortDomain[T = Wrap[T = Colour]])` | loads | refused | loads |
| `fF(wrap(v: red))`, `fF(x: Fillable)` | loads | refused | loads |
| `holder(d: red)`, `entity holder(d: SortDomain)` | loads | refused | loads |
| `count([red])`, `count(xs: List[T = SortDomain])` | loads | refused | loads |
| `rule r(?x: SortDomain) :- ?x = red` | loads | refused | loads |
| `g() -> SortDomain = red` | refused: "an abstracting return" | refused: "expected SortDomain, got Colour" | refused: "an abstracting return" |

`r(?x)` answers one conditional solution either way, its residual `domain(?_, SortDomain), eq(?_,
red)`: a spec has no domain. Older, not changed.

**Checked, no change.** `Dictionary.instance[SortDomain[T = Colour]]()` is refused either way before
any provider is asked: "nothing in `SortDomain`'s chain declares an operation, so it has no
dictionary". So the reader that falls back to a spec as its own provider when no row stands
(`instances.rs`, `dictionary_instance_call`) is not reached. The readers that list every provider
of a spec (`provides_rows_of_spec`) now see written domains only. One is reached with `SortDomain`,
the refusal of a domain written at a tuple, which asks about written rows. The others serve
operation calls, witness provisions or type-constructor inference; no program measured reaches
them with `SortDomain` or `Fillable`, which declare no operation.

**Measured, the debug CLI** (`docs/measurements/077-s3b/sd/run.sh`), made at the call and with the
rows stored again by a temporary switch (`ANTHILL_SD_STORED=1`, which also makes nothing at the
call): every program answers the same, 69 lines alike. With the one-type refusal, `inside`,
`inside-bool` and `generic-inside` are each refused with one error, the new sentence; at 9637f3be6
they loaded, and `inside`'s `colIB` answered nothing, silently, while the search refused
`countAt[X = Inside[T = Bool]]`. New programs:

| program | answer (either way) |
|---|---|
| `fillable`: `Fillable` at `Plain` (no domain written), `Inside` (its own conditional one), `V` (an unconditional one), `Colour` | 1 each |
| `open`: `countAt()` with nothing saying `X`; a guard `declaredSD(?w)` with nothing saying `A` | refused before the search: "expected a type for 'X', got unconstrained"; "the clause declares none, and a rule takes no dictionary it does not declare" |
| `requires`: `Hue requires Base2`, nothing providing it | refused, `check`: "no provider answers `sdr.Base2`"; `countAt`: "a provision answers it, but `sdr.Base2` beneath it does not hold" |

So a goal whose type is open does not reach the search in these spellings, and the made domain
holds the sort's `requires` as the row did.

**Older, found on the way, not changed.** A written domain's `fill` head is not typed at the
provision's type (since S2b, 2026-12-03).
- `own-narrowfill`: `provides SortDomain[T = Inside[T = T]] where rule fill(inside(v: red)) :- true
  end` loads. `countAt[X = Inside[T = Bool]]` answers 1: it counts `inside(v: red)` as an
  `Inside[T = Bool]`. Unsound. `colIB` answers nothing.
- `foreign-fill`: `Hue`'s written `fill(red)`, `red` a `Colour`, loads. `colH` answers nothing;
  `countAt[X = Hue]` answers 0.

**Tests moved.**
- `wi_hwd8a …::a_written_sort_domain_at_a_tuple_is_refused`: its control wrote `Inside`'s domain
  for `Inside[T = (Colour, Colour)]` alone, which loaded. It is refused now by the one-domain
  rule, with one error. The control writes `Inside[T = T] :- SortDomain[T = T]`, and
  `countAt[X = Inside[T = (Colour, Colour)]]` answers 9.
- `wi_5g28a …::every_sort_with_a_domain_gets_its_rows` became
  `every_sort_with_a_domain_has_one_made_at_the_call`: no row is stored, and `Colour`'s and
  `Wrap[T = Colour]`'s domains answer 3 each through a rule body.
- `wi_je2mt …::a_sort_no_provision_speaks_for_derives_its_own_domain` became
  `…_has_its_own_domain`: three colours, and no row.
- `wi869 …::a_conditional_provisions_goals_answer_a_reflect_query`: 12 rows, where 16 counted
  `Pair`'s two derived domain rows.
- New: `wi_v69ps_s3b_one_domain_per_sort_test.rs`. Beside the tests of the one-type refusal and of the
  made domain: `a_value_of_a_sort_with_a_domain_is_a_sortdomain_value` (item 7) and
  `a_rule_passes_on_no_sortdomain_it_does_not_declare` (item 8: `rule open(?x, ?n) :- ?n <=>
  D.tag(?x)`, `tag` requiring `SortDomain[T = X]`, is refused at load; with item 8 backed out it
  loads, and `open(green, ?n)` answers 1).

**Back-outs** (MEASURED 2026-12-18, temporary switches since removed; the 67 test files that use a
domain, 910 tests, optimized):

| backed out | fail |
|---|---|
| nothing | 0 |
| nothing made at the call, no row stored | 224, in 47 files |
| an arrow read as its `Function` application (item 4) | 13 (`s3b6b` 3, `s3b6pp_check_at_load` 4, `s3b6pp_provider_chains` 4, `s3b6p` 1, `hwd8a` 1) |
| the one-type refusal (item 1) | 2 (the new test; `hwd8a`'s tuple refusal) |
| the made binding (item 7) | 1, the new value test |
| `spec_has_any_providers` (item 8) | 0 of the 910; the new rule test, written for it, fails |
| the rows stored again (`ANTHILL_SD_STORED=1`) | 15: 4 assert no row stands, 11 list a sort's provisions exactly; every answer the same |
| a written row answering in place of a made one | 0, by design: a block's conditions are the domain's (S2b), so the two are one dictionary. A one-line provision is the exception, below |
| the layout caches cleared (item 9) | 0, by design: no pass lays a domain's dictionary out before `derive_sort_domains` |

**Load cost** (the release CLI, `docs/measurements/077-s3b/sd/empty.anthill`, the stdlib's sealed
load; minimum of 11 runs each, made and stored interleaved): made 431.2 ms, stored 456.6 ms, 5.6%
less; `sort_domain_derive::run` 0.69 ms, where it was 1.32 ms. A first run, not interleaved, gave
427.5 ms and 457.0 ms.

**Older, found on the way, NOT CHANGED: a one-line written `SortDomain` provision is not checked
like a block.** A block's conditions must be `SortDomain` at the sort's parameters (S2b). A
one-line provision's are not checked, and the derived `fill` reads its dictionary by position. The
layout check counts the slots; it does not see what they hold. Same made and stored.
- `Box provides SortDomain[T = Box[T = T]] :- Tagged[T = T]`, where a witness `W provides
  Tagged[T = Colour]`: `SortDomain[T = Box[T = Colour]].fill(?x)` answers `box(v: w1)`,
  `box(v: w2)`, `box(v: w3)`, `W`'s values in a `Box[T = Colour]`; `countAt[X = Box[T = Colour]]`
  answers 3. Unsound.
- `Pair provides SortDomain[T = Pair[A = A, B = B]] :- SortDomain[T = B], SortDomain[T = A]`, the
  order swapped: `fill` at `Pair[A = Colour, B = Bool]` answers `pair(a: true, b: red)`, … (6).
  Unsound.
- The typed columns answer right: they build the provider from the type.
- And such a sort's `Fillable` is made from its constructors' domain, beside the written
  `SortDomain` (review finding): the two read different dictionaries where the conditions differ.
- `Box provides SortDomain[T = Box[T = T]] :- SortDomain[T = T]`, the domain's own condition,
  answers right: `box(v: red)`, `box(v: green)`; 2.

**The review** (/code-review high, 2026-12-18), six findings:
1. The one-line provision, above: pre-existing, for the user.
2. `Fillable` made beside a written one-line `SortDomain`: the same hole, for the user.
3. `sort_provides` reaching `SortDomain` through another sort: not reachable. A data sort cannot
   be provided ("declares constructors, which makes it a DATA sort"), and a spec has no domain
   (`requires SortDomain[T = Sp1]` is refused at its call).
4. A binding with one variable in two slots (`Pair[A = ?x, B = ?x]`): refused at load already, by
   the `Fillable` requirement.
5. `made_domain_conditions`' empty answers, which its callers rule out: made `expect`s.
6. The written-row answer has no test: by design, as above, until the one-line provision is
   decided.

**The provision oracle** (MEASURED 2026-12-18, `ANTHILL_PROVISION_ORACLE=1 ANTHILL_TEST_OPT=2
scripts/test.sh -p anthill-core`): on the shared base, 10 934 / 0 / 7 in `wi_tests`, the oracle
observed ON; with `ANTHILL_TEST_TWO_STEP_LOAD=1`, the same, the recipe observed TWO-STEP.
`scripts/families.sh`: green, no verdict moved.


**The gate** (MEASURED 2026-12-18, on 9637f3be6 with this step): `scripts/test.sh` 13 711 / 0 / 26,
36 binaries. No stdlib file changed.

### The spec text (applied 2026-12-18, "Apply as shown")

kernel-language.md §5.3, after the paragraph that defines `Wrap` and `countAt` ("How `fill` is
threaded"): **A sort has one domain**. Shaped with the user: a full program first, then its point;
positional type arguments throughout; `Inside` written out in the text, so every name it uses is
defined there. Its programs are in `docs/measurements/077-s3b/sd/` and `run.sh` runs them:
`one-type.anthill` (refused at load), `every-type.anthill` (3 at `Inside[Colour]`, 2 at
`Inside[Bool]`), `bare-tag.anthill` (1 and 1), `bare-inside.anthill` (refused at load).

Asked by the user on the way, and answered with those programs:
- Why a domain written for `Inside[Colour]` only is refused. It gives `Inside[Bool]` no values,
  and giving `Inside[Bool]` the constructors' values instead gives `Inside[Colour]` two lists of
  values (the analysis of 2026-12-16, above).
- Whether `T = ?`, or the bare `Inside`, says "every type". Both do, and neither is `T`: in
  `sort Inside[T]` the bare `Inside` is `Inside[?]`, a logical variable other than `T` (§5.3, "the
  sort's bare name there is another instance, its slots at `?`"). So it serves where nothing reads
  `T` (`Tag[T]` with `entity tag`), and is refused where a condition reads `T`
  (`SortDomain[Inside] :- SortDomain[T]`). That refusal names `Fillable` ("`Inside` provides
  `SortDomain`, which requires `Fillable`, but `Inside` does not provide `Fillable`"), not its
  cause; offered to the user, not asked for, left as it is.
- `Self` in the binding. `provides SortDomain[T = Self] :- SortDomain[T = T]` loads on one line
  and counts 2 and 2; with a block whose `fill` calls `SortDomain[T = T].fill(?x)`, or
  `SortDomain[T].fill(?x)`, it is refused, "a companion receiver's type bracket is not read
  here", where the same block under `Inside[T]` loads. Older, not changed.

Decided with the user (2026-12-18): "So, if Inside have type-param T, then domain should be for
Inside[T]. (or Inside. Note, that type-parameters are synomim to ligical type-vars)"; then the text,
"Apply as shown".

### The old domain spellings, removed (built 2026-12-18)

Decided with the user (2026-12-18): "but we removed domain ? Where it left - it need to be
removed"; "as the next step"; then "we can not bother. Just delete all special handling of
domain".

**What was removed.** Two spellings that read or wrote a sort's domain outside `SortDomain`:
- The derived VALUE FACE `<Sort>.domain` (WI-20260911-WT8WG). Before, this loaded:
  ```anthill
  sort Colour
    entity red
    entity green
    entity blue
  end
  rule viaGoal(?x) :- Colour.domain(?x)
  sort Driver
    operation qFace() -> Int64 effects {Error} = Colour.domain.takeN(5).length()
    operation qList() -> Int64 effects {Error} = List[T = Colour].domain.takeN(5).length()
  end
  ```
  `viaGoal` answered `red`, `green`, `blue`; `qFace` 3; `qList` 5. Now the loader mints no
  `.domain` name, so each of the three is refused at load as an unknown name is ("names
  nothing", "unknown functor"). A domain wanted as a value is a typed rule cited by name:
  `rule colours(?c: Colour) :- true`, `colours.takeN(5)` is 3.
- A sort's own `rule domain(?x)`, which REPLACED the sort's derived domain. Before,
  `sort Hue { entity hr; entity hg; rule domain(?x) :- ?x <=> hr() }` gave `?x: Hue` and
  `SortDomain[Hue].fill` the one value `hr`. Now it is an ordinary rule: the column and `fill`
  give `hr`, `hg`, and `Hue.domain(?x)` gives `hr`.
- With them, three refusals: a 2-ary `domain` in a sort ("has a 2-ary clause"), a `domain` rule
  beside a `SortDomain` block ("writes its domain twice"), and a `domain` rule in a sort with type
  parameters (WI-743). Each refused a spelling that no longer means anything special.

The programs are in `docs/measurements/077-s3b/old-domain/` (`face.anthill`, `body.anthill`);
`run.sh` runs them through the CLI, `before.txt` on 9637f3be6 with the `SortDomain` step and
`after.txt` with this one.

**Sites.** `kb/load.rs`: `mint_domain_value_face_name`, `DefinePass::exit_scope` and the
free-standing `entity E`'s mint removed; `derive_sort_domains` reads a `SortDomain` block only.
`kb/fill_derive.rs`: `value_face_symbol`, `emit_value_face`, `is_finite_primitive_qn` removed; an
infinite primitive's `fill` is the internal `<P>.__fill` (it was `Int64.domain`), as every derived
sort's is. `kb/mod.rs`, `layer.rs`, `deep_clone.rs`: the `domain_value_face_declined` record
removed. `kb/typing/relation.rs`, `rule_dispatch.rs`: `domain_value_face_refusal` removed. The
labels of a derived domain's cases are unchanged (`IntList.domain-i_cons`).

**Where a sort has no domain, the refusal says why.** The value face carried the reason the
derivation recorded (`KnowledgeBase::sort_domain_decline_reason`): `Hs.domain(?x)`, over
`sort Hs[T] { entity hs(m: Map[K = T, V = Unit]) }`, was refused naming the field. With the face
gone nothing read the record, and `SortDomain[Hs[T = Int64]].fill(?x)` was refused "no impl
provides `SortDomain`; declare `provides …` on the carrier or on a witness sort", advice that
cannot repair a field (review finding). Now: "`Hs` has no domain, so no provider answers
`SortDomain` at it: field `m` of constructor `Hs.hs` has a type with no `SortDomain`"
(`typing::synth::declined_domain_of`).

**Tests.** `wi_v69ps_s3b_old_domain_spellings_test` (new, 4 rows): the face names nothing, with
the control `colours` (3); a rule named `domain` is ordinary (2, 2, 1); a second load does not
double the domain (3 clauses); a sort with no domain says why, with the control `Hs` over a
`Bool` field (2). `wi_wt8wg_domain_value_face_test` deleted (17 rows, all of the face; its
kernel-test row is held by `wi_dapcn_s35e_no_type_off_a_value_test` and others). Moved to the new
spellings: `wi743` (the narrowing written in a `SortDomain` block; the explicit member goal on
`Colour.__fill`; the 2-ary refusal's row deleted), `wi_5tk6b` (`Int64.domain` names nothing),
`wi_shed7` (`List[T = Letter]`'s domain cited through a typed rule), `wi_g8e02` (the face's label
row taken out), `wi_v69ps_s3b6pp` (the face-refusal row deleted), `wi_v69ps_s3b_check_member`
(`Pal` writes a block), `wi_v69ps_provision_rule_members` (the "twice" row deleted), and the
docs of `wi_5g28a`, `wi_yr3n7`, `wi_9wvt7`. The example `classic-mini/map-colouring` counts its
colours with `colours.takeN(9)` (README too): 6 and 3, as before.

**Back-outs** (MEASURED 2026-12-18). The removal: `before.txt` against `after.txt`, above —
`the_value_face_names_nothing` and `a_rule_named_domain_is_an_ordinary_rule` fail on the build
before. The reason: `declined_domain_of` answering `None`, `a_sort_with_no_domain_says_why` fails
and the three other rows pass.

**The review** (/code-review high, 2026-12-18), four findings: the reason nothing showed (fixed,
above); a leftover alias in `derive_sort_domains` (fixed); kernel-language.md still describing
`<Sort>.domain` (applied, below); WI-20260911-WT8WG open for a feature now removed (asked of the
user).

**The gate** (MEASURED 2026-12-18, on 9637f3be6 with the `SortDomain` step and this one):
`scripts/test.sh` 13 696 / 0 / 26, 36 binaries (13 711 − 17 − 2 deleted + 4 new).
`scripts/families.sh`: green, no verdict moved. One stdlib file changed, a comment
(`reflect.anthill`).

**Measured for the next step.** `docs/measurements/077-s3b/rule-member/` (`run.sh`,
`before.txt`): a one-line `provides` of a spec with an operation member takes the sort's own
operation (`op-oneline`, 7); one of a spec with a rule member does not take the sort's own rule
(`rule-oneline` warns at run time, "implements no rule `pick`"; `sd-oneline` ignores the sort's
own `fill`). The user (2026-12-18): "It should be the same." The spec text for it is shown, not
applied.

### The spec text (applied 2026-12-18, "Apply as shown")

kernel-language.md, four places:
- The labels of derived clauses (§1, "A clause the loader derives has a label too"): the clause
  "and a sort domain's own clause `<Sort>.domain`: the principle's and the domain's own names"
  deleted. The next sentence was kept as shown: "A domain's case for a constructor is labeled with
  the domain's name, `-` and the constructor's (`IntList.domain-i_cons`)". It now says "the
  domain's name" where §5.3 says a sort's domain has no name; a wording without it was offered to
  the user.
- §5.1, the derived members of a closed sort: the `<Sort>.domain` bullet deleted.
- §5.3, the heading "A closed sort defines its DOMAIN": "; the value face, WI-20260911-WT8WG"
  dropped.
- §5.3, the three paragraphs "`<Sort>.domain` is the VALUE face …", "`<Sort>.domain` is superseded
  by `SortDomain[T].fill` …" and "Any sort may write its own `domain` …" replaced by: "A domain
  wanted as a value is a typed rule cited by name. `rule colours(?x: Colour) :- true` holds every
  `Colour`. `colours.takeN(5)` gives three rows. A sort's domain has no name of its own:
  `Colour.domain` names nothing. A rule named `domain` in a sort's body is an ordinary rule." What
  the third paragraph said that still holds, that a written domain refutes a value of its sort it
  does not list, is said where a written domain's `check` is (§5.3, "A written domain's `check` is
  derived from its `fill`"; and "A written domain may list fewer values than its sort has").

Decided with the user (2026-12-18): "Apply as shown".

### A `provides` line takes the sort's own rules (built 2026-12-18)

Decided with the user (2026-12-18): "It should be the same." — a rule member is taken as an
operation member is. The spec text (kernel-language §8.7), "Apply as shown": "A `provides` line
with no block uses the sort's own operations and rules of the names the spec declares; its
conditions reach no body. A rule written inside a `where` block belongs to the block only. A name
written both in the sort and in its block is refused at load. If neither writes a name, the
spec's default or the derived one is used. If there is none, the `provides` line is refused at
load."

The program it is about:

```anthill
namespace demo
  sort Pick
    sort T = ?
    rule pick(?x)
  end
  sort Colour
    entity red
    entity green
    rule pick(red) :- true
    provides Pick[T = Colour]
  end
  rule q(?x) :- Pick[Colour].pick(?x)
end
```

Before, `q` warned at run time, "`Colour` implements no rule `pick` of `Pick`", and answered
nothing. Now it answers `red`.

**What was built.**
- The parse IR says whether a `provides` clause has a block, and the names of the rules it writes
  (`ProvidesClause::block_rules`); the loader keeps them on `WrittenProvidesClause`.
- `load::file_line_members`, at the drain after `file_block_members`: for a clause with no block,
  or a block of operations alone, each rule member the spec declares is the provider's own rule
  of that name (`load::own_rule_of`). It is filed as written in the sort
  (`kb::WrittenIn::Sort`). A provider that writes none is refused. A forwarding (`Mid provides
  Pick[T = T]`) owes nothing (`typing::written_provision_forwards`).
- `load::file_block_members`: a member a block does not write is the provider's own rule of that
  name, as an operation the block does not write is the provider's own (MEASURED for operations,
  before the step: a block that writes `b` beside a sort's own `a` answers 1 for `a` and 2 for
  `b`). Where neither writes it, the block is refused, and the sentence now names the sort.
- `load::derive_sort_domains`: a `provides SortDomain` line takes the sort's own `fill` as its
  domain, and its own `check` beside it. With no own `fill`, the domain is derived, as before.
- Refused at load, new: a name written in the sort and in its block (`Loader::admit_block_rule`);
  a member rule that takes another number of arguments than the spec declares
  (`load::member_arity_misfit`), in a block too — before, a block's `pick(red, red)` for `rule
  pick(?x)` loaded and the dispatch answered nothing; a block's `fill` beside the sort's own
  `check`, and a sort's own `check` on a line with no own `fill` (not built: a domain's `fill`
  and `check` are read in one place); a written `fill` on a `Fillable` provision, in a line or a
  block — `Fillable`'s `fill` is the sort's domain and `fill` under a `Fillable` requirement is
  not dispatched, so it was read by nothing, and before it loaded and the derived domain
  answered; and a line beside an unconditional block of the same spec at the same sort, which
  §8.7 already forbids ("a spec provided in two clauses may not carry a block yet"), and which
  loaded before with the block's rule answering. Beside a conditional block, the block's own
  refusal ("in another clause too") is the one report, and the line adds none.
- The dispatch reads the sort's own rule as an ordinary rule: `WrittenIn` is on the rule-member
  table and on `SortDomainKind::Written`. `lower_apply_member` and `fill_goal` hand it no
  dictionary; the waiting clause in front of its `check` hands its cases nothing; the weave of a
  conditional block's reads skips it; a copy of its `fill` in a derived `check` is not read as a
  block's clause (`KnowledgeBase::is_clause_of_a_block`). No program that loads tells these apart
  today: a sort's own rule that reads its spec at its own parameter is refused at load
  (`rule-cond`, `rule-cond2`, `rule-cond3`, `sd-cond`), so a dictionary has nothing to reach.

**Measured.** `docs/measurements/077-s3b/rule-member/` — `run.sh`, 29 programs; `before.txt` on
the build before the step, `after.txt` on the build after. The build before was made in the
scratchpad from 9637f3be6 with the saved `SortDomain` step and the removal step's diff applied,
without that step's two review fixes, which touch no rule member; on the six programs measured
earlier on the real build, it printed the same, but for the paths. What moved:

| program | before | after |
|---|---|---|
| `rule-oneline`, `rule-req`, `witness`, `cond-line`, `own-reads`, `op-block-own` | run-time "implements no rule `pick`" | `red`; 1; `green`; `box(v: a)`; `red`, `green`; `red` |
| `sd-oneline` | `hr`, `hg` | `hr` |
| `sd-check` | `hg` holds | `hg` refuted (the sort's own `check`) |
| `sd-own-reads` | `hr`, `hg`, `hb`; 3 | `hr`, `hg`; 2 |
| `block-own` | refused: the block writes no `pick` | `pick` `green` (the sort's), `spare` `red` (the block's) |
| `rule-noown`, `rule-arity` | loaded; run-time "implements no rule" | refused at load |
| `rule-both`, `sd-both` | loaded; the block's rule answered | refused at load |
| `block-arity` | loaded; no answer | refused at load |
| `sd-mixed`, `sd-owncheck` | loaded; the derived `check` answered | refused at load |
| `fillable-line`, `fillable-block` | loaded; the derived domain answered | refused at load |
| `block-and-line` | loaded; the block's `pick` answered, `red` | refused at load: "provides `Pick` in another clause too, which has a `where` block" |

Unchanged, by design: `op-*`, `rule-block`, `spec-forward` (`red`), and the four `*-cond*`
refusals.

**Tests.** `wi_v69ps_s3b_line_rule_members_test` (new, 7 tests). Back-outs, MEASURED one at a
time with temporary switches, each named at its test: the line's filing (5 tests fail), the
`SortDomain` line (2), the both-check (1), the arity check (1), the block's own fallback (1), the
mixed refusal (1), the forwarding guard (1), the `Fillable` block refusal (1). The five dispatch
branches above, backed out one at a time, fail nothing, as said.

**Moved.** `wi_v69ps_provision_rule_members_test`'s `DOMAINS` wrote a rule of `Colour`'s own
named `fill` beside its `SortDomain` block (decided 2026-12-03: "a head in a block always names
the block's own rule", so the two stood apart). §8.7 now refuses the pair; the row keeps the
block's domain and `Nat`'s recursion, and the pair's refusal is `both_fill` in the new test.

**The review** (/code-review high, 2026-12-18), six findings. Fixed: a `Fillable` line's own
`fill` filed and read by nothing (now refused, line and block); an unrelated rule `check` of two
arguments refused with the wrong sentence (it now names the arity); alternatives of one spec
refused once per clause (now once); this record's word on how `before.txt` was made. Left for the
user: kernel-language §8.7 does not yet state the block's fallback, the arity rule, and the two
`fill`/`check` refusals; and the both-check covers a block's helpers as well as its members,
which the approved text says ("a name") and proposal 077 §2 had said never collide.

**The gate** (MEASURED 2026-12-18, on 9637f3be6 with the `SortDomain` step, the removal step and
this one): `scripts/test.sh` 13 703 / 0 / 26, 36 binaries (13 696 + the 7 new).
`scripts/families.sh`: green, no verdict moved. A first run failed two rows of
`wi_v69ps_provision_rule_members_test`: `DOMAINS`' own `fill` beside its block (moved, above), and
a conditional block beside a line of the same spec, refused twice where the row pins one refusal
(the line now stands aside there, above). No stdlib file changed in this step.

The two controls (MEASURED 2026-12-18, the same tree):
- `ANTHILL_PROVISION_ORACLE=1 ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p
  anthill-core`: 12 607 / 0 / 9, the oracle observed ON.
- `ANTHILL_TEST_OPT=2 ANTHILL_TEST_FRESH_LOAD=1 scripts/test.sh -p anthill-core`: 12 606 / 1 / 9.
  The one is `wi_64272`'s `a_later_load_may_not_make_a_sealed_specs_member_a_row`, with the two
  `Monad` refusals (`provides Monad[M = Option]` at 33:3, and `Result`'s) that WI-20261205-ZJNDG
  records under this recipe since 2026-11-26: its subject is a later load, which the one-call
  recipe has none of. Not this step's. The ticket's five other rows under this recipe pass now.

**Not settled with the user.** The spec text for the block's fallback, the arity rule, where a
domain's `check` is written and the `Fillable` refusal (offered, not applied); whether the
both-check covers a block's helpers, as the approved text's "a name" does today. (2026-12-19: the
first three are applied, "Apply as shown" — "The spec text (applied 2026-12-19 …)" below; the
`Fillable` refusal went with `Fillable`. A block's helpers: refused as built, "refuse for now"
(user, 2026-12-19), in "A block's helper and a rule of the sort, of one name" below.)

### `Fillable` removed (built 2026-12-19)

Decided with the user (2026-12-19): "In such case, we should remove Fillable", after "better
remove Fillable at all" and "The idea was, that Fillable will be an interface, but looks its
failed." Why it failed: a call through a `Fillable` requirement was never dispatched. Since 077
S2c (2026-12-03) a goal of its `fill` was refused at load, "not dispatched yet", because a
`Fillable` dictionary had no `SortDomain` chain slot and a domain's `fill` would read its parts one
slot off. And every type's `Fillable` was its own domain, through `SortDomain provides Fillable[T =
T]`. A generator supplied from outside the type works through any spec's rule today:

```anthill
sort Pick
  sort T = ?
  rule pick(?x)
end
sort OnlyRed
  provides Pick[T = Colour] where
    rule pick(red) :- true
  end
end
rule picks[A](?x: A) :- Pick[T = A], Pick.pick(?x)
```

cited at `Colour`, answers `red` alone (MEASURED 2026-12-18).

**What changed.**

- The library: `sort Fillable` is deleted. `SortDomain` provides nothing and declares its own
  `rule fill(?x)`, with the doc `Fillable` had (mode out and in; a rule, not an operation;
  declared untyped).
- The member is `anthill.reflect.SortDomain.fill` (`typing::SORT_DOMAIN_FILL`), where it was
  `anthill.reflect.Fillable.fill`. The test "is this `SortDomain` or `Fillable`"
  (`is_domain_spec`) is gone; its callers ask `is_sort_domain_spec`.
- A tuple's `SortDomain` dictionary is ONE level: `Dictionary(c₁ … cₙ, impl: NamedTuple,
  labels: (l₁, …, lₙ))`, one component's `SortDomain` per sub. It was `Dictionary(‹its
  Fillable›, impl: NamedTuple)`, the labelled one inside. The five builders (the resolver's
  `tuple_domain_evidence`, the derived fill's `Evidence::Tuple`, the typer's
  `domain_dictionary_over` and `sort_domain_route`, the provider search's `tuple_instance`) and
  the three readers (`tuple_fill_goal`, `provider_type`, `tuple_component_dictionaries`) changed
  together. `tuple_fillable_dictionary`, which unwrapped the inner one, is deleted.
- Deleted with `Fillable`: the refusal of a goal of `fill` under a `Fillable` requirement, and
  the two refusals the rule-member step added for a `Fillable` line beside the sort's own `fill`
  and for a `Fillable` block. `member_weave` still refuses `fill` under a spec other than
  `SortDomain`; that is reachable only beside the refusal of that spec's own `provides
  SortDomain` (MEASURED, `dom2.anthill`).
- `sort_domain_sub_offset` is unchanged code: `SortDomain`'s chain is now empty, so a domain's
  offset is what the sort's named requirements put there.

**Measured** (`docs/measurements/077-s3b/no-fillable/`, `run.sh` on the build before the step
and after it, `before.txt` / `after.txt`). Every program that names `SortDomain` answers the
same on both builds:

| program | before | after |
|---|---|---|
| a tuple's domain by a typed column, `pairs(?x: (a: Colour, b: Bool))` | 4 | 4 |
| `(b: false, a: green())` checked by label | 1 | 1 |
| at a sort's parameter, `Wrap[T = (a: Colour, b: Bool)].el(?x)` | 4 | 4 |
| through `requires SortDomain[T = X]` at a tuple | 1 | 1 |
| `SortDomain[T = (a: Colour, b: Bool)].fill` / `.check` (good, bad) | 4 / 1, none | 4 / 1, none |
| a sort's tuple field, `Pair2[T = Colour]`; a nested tuple | 4; 8 | 4; 8 |
| a clause's type variable read off a cited tuple's dictionary | 4, 4 | 4, 4 |
| `SortDomain[T = Colour].fill(?x)`, by name and through a requirement | 3, 3 | 3, 3 |

The programs that name `Fillable` say another thing:

| program | before | after |
|---|---|---|
| `import anthill.reflect.{Fillable}` | loads | "unresolved import 'anthill.reflect.Fillable'" |
| `requires anthill.reflect.Fillable[T = X]` | loads | "names `anthill.reflect.Fillable`, which is declared nowhere" |
| `rule fill(h) :- true` beside `provides anthill.reflect.Fillable[T = Hue]` | "writes `fill` and provides `Fillable` … nothing reads it there" | "unresolved name 'anthill.reflect.Fillable'" (and a second error on the binding) |
| `anthill.reflect.Fillable[T = Colour].fill(?x)` | "not dispatched yet" | "unresolved type name 'anthill.reflect.Fillable'" (and "names nothing") |

**Tests.** New: `wi_v69ps_s3b_no_fillable_test` (2 tests). Moved off `Fillable`:
`wi_hwd8a_tuple_domain_and_pattern_test` (`fillableAt` became `sdAt`, under `requires
SortDomain[T = X]`), `wi_v69ps_s3b_one_domain_per_sort_test` (`fillableAt` became `sdAt`; `fF(x:
Fillable)` became `fWAny(x: SortDomain)`), `wi_5g28a_sort_domain_test`, `wi860…`, `wi862…` (the
filtered spec list). Deleted rows: the `Fillable` goal in `wi_v69ps_s3_domain_by_head_test` and
`wi_v69ps_provision_rule_members_test`, and `fillable_line` / `fillable_block` in
`wi_v69ps_s3b_line_rule_members_test`. The rule-member step's measurement
(`rule-member/after.txt`) is that step's build. On this step's build
(`rule-member/after-no-fillable.txt`) three of its programs answer otherwise: `fillable-line` and
`fillable-block` are refused for the unresolved name, and `sd-cond`'s refusal names
`anthill.reflect.SortDomain.fill` where it named `anthill.reflect.Fillable.fill` (the same
refusal). The other 26 answer as they did.

**Back-outs, MEASURED** (temporary switches, since removed; 0 left):

- [S] the library's `sort Fillable` put back (`T` and `rule fill(?x)`): both new tests fail (the
  import loads clean; `Fillable` resolves). 51 other domain rows pass.
- [L] a derived domain's offset forced to 0 and the layout check off: of 348 domain rows, exactly
  `wi_v69ps_s3b6pp_provider_chains_test::a_named_requirements_parameter_is_read_off_its_own_slot`
  fails. `wi_shed7_fillable_test::a_dictionary_the_typer_builds_is_read_at_its_layout`, which [L]
  reddened while `Fillable` held the first slot, passes by design now: `Wrap`'s offset is 0. A
  plain `requires PartialEq[T = T]` on `Wrap` puts no slot there either (the program passes under
  [L]; `layout.anthill`).
- The whole step: the build before it, on the same programs (the tables above).

**Not changed, for the user.** `docs/kernel-language.md` §5.3 said the member is a sort's `fill`
"(through `Fillable`, proposal 067)": the words are deleted since, "Apply as shown" (below).
Proposal 076 Stage D decided `@[fair]` on `Fillable.fill` (2026-11-28); that member is
`SortDomain.fill` now, the earlier wording there, and 076 says so since (user, 2026-12-19, "let
fix proposal").

**Review** (/code-review high): six findings. Fixed: a library doc line rejoined to 127
characters; `member_weave`'s doc now says its kept `fill` refusal is met only beside the refusal
of a spec's own `provides SortDomain`; the rule-member measurement's `fillable-*` rows are noted
above as that step's build. Left for the user: the §5.3 spec sentence and proposal 076 Stage D
(both above), and the layout offset, guarded now by the one named-requirement row ([L]).

**Gate** (MEASURED 2026-12-19, on the tree with the three earlier uncommitted steps):
`scripts/test.sh` 13 705 / 0 / 26, 36 binaries (13 703 + the 2 new); `scripts/families.sh` green,
no verdict moved; the provision oracle under the two-step load (`ANTHILL_PROVISION_ORACLE=1
ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p anthill-core`) 12 609 / 0 / 9,
oracle OBSERVED ON. The library and two comments changed after the gate, comments only.

### The spec text (applied 2026-12-19, "Apply as shown")

kernel-language.md, two places:
- §5.3, a domain at a type variable: "(through `Fillable`, proposal 067)" deleted. The sentence
  reads: "a `SortDomain[T = T]` dictionary, where `anthill.reflect.SortDomain` is the kernel spec
  whose member is a sort's `fill` and whose instances the loader derives for every sort with one."
- §8.7, after "If there is none, the `provides` line is refused at load.", three paragraphs:

  > If the `where` block does not write a rule that the spec declares, the sort's own rule of
  > that name is used. For example, `Pick` declares `rule pick(?x)` and `rule spare(?x)`.
  > `Colour` writes `rule pick(green) :- true` in its body, and its block writes only `rule
  > spare(red) :- true`. Then `Pick[Colour].pick(?x)` answers `green`, and
  > `Pick[Colour].spare(?x)` answers `red`.
  >
  > A rule written for the spec, in the sort's body or in the block, takes as many arguments as
  > the spec's rule of that name. If `Pick` declares `rule pick(?x)` and `Colour` writes `rule
  > pick(red, red) :- true`, then `provides Pick[Colour]` is refused at load.
  >
  > If a sort writes `SortDomain`'s `check`, it writes `fill` in the same place: both in the
  > `where` block, or both in the sort's body. If `Hue` writes `rule check(hr) :- true` and
  > `provides SortDomain[Hue]`, and no `fill`, the load is refused.

  The sentence that followed in the same paragraph, "A block is admitted in a sort or enum body
  only, and `where` with no `:- goals` is legal.", is its own paragraph now, after the three, its
  words unchanged. The fourth sentence offered with these, that a sort writes no `fill` for
  `Fillable`, went with `Fillable`.

The examples, MEASURED on the build of this tree (2026-12-19,
`rule-member/after-no-fillable.txt`): `block-own` answers `green` for `pick` and `red` for
`spare`; `rule-arity` is refused, "`rmarity.Colour`'s rule `pick` takes 2 argument(s), and `Pick`
declares `pick` with 1", and `block-arity` the same for a block; `sd-owncheck` is refused,
"writes its own `check` … for its `provides SortDomain` line, and no `fill`", and `sd-mixed` (the
block writes `fill`, the sort its own `check`) is refused too.

Decided with the user (2026-12-19): "Apply as shown".

### A block's helper and a rule of the sort, of one name (decided 2026-12-19)

Decided with the user (2026-12-19): "so, refuse for now". A rule that a `where` block writes and
its spec does not declare (a HELPER) may not share a name with a rule the sort writes in its
body, as a member may not (kernel-language §8.7: "A name written both in the sort and in its block
is refused at load"). `Loader::admit_block_rule` has refused it since the rule-member step; proposal
077 §2 had said a block's rules collide with nothing, and now says this.

```anthill
namespace helpers
  sort Pick
    sort T = ?
    rule pick(?x)
  end
  sort Colour
    entity red
    entity green
    rule near(green) :- true
    provides Pick[Colour] where
      rule near(red) :- true
      rule pick(?x) :- near(?x)
    end
  end
  rule q(?x) :- Pick[Colour].pick(?x)
  rule s(?x) :- Colour.near(?x)
end
```

Refused at load: "`near` is written both in `helpers.Colour` and in this block — a name is written
once: in the block, or in the sort with a `provides` line that has no block (kernel-language
§8.7)". With the check backed out ([B]) it loads, and `near` has two meanings in one sort: `q`
answers the block's `red`, `s` the sort's `green`. With the sort's rule named `close`, it loads:
`q` `red`, `s` `green` (MEASURED 2026-12-19; `docs/measurements/077-s3b/block-helpers/`).

Pinned by `wi_v69ps_s3b_line_rule_members_test::a_blocks_helper_may_not_share_a_name_with_the_sorts_rule`
(new). Under [B] it fails, with `a_member_neither_writes_or_writes_twice_is_refused`; the file's six
other tests pass (MEASURED).

**For now: the question behind it is open.** A block treats operations and rules differently
(MEASURED on the merge, df64891b3):
- An operation the spec declares, written in a block, is the sort's own: `Colour.name(red())`
  answers 6, as `Named.name(red())` does. A helper operation in a block is refused at load:
  "`Named` declares no operation `helper`. A provision's block holds that spec's own members
  (proposal 066); write a helper outside it, with its own `requires`" — proposal 066 §5 question 2,
  decided 2026-09-19, which records the reason: a helper's own `requires` already answered the
  cases at hand.
- A rule written in a block is given a name of its own at parse time (`pick#Pick`,
  `parse/convert.rs`, `block_rule_names`), and is reached only through the provision:
  `Colour.pick` and `Colour.near` name nothing. A helper rule in a block is allowed (proposal 077
  §2).

Two ways to make them one were shown to the user, not decided: helpers outside the block for
rules as for operations (a block holds its spec's members, which are the sort's own; the names of
a block's own go); or local helpers in a block for operations as for rules (reverses 066's
decision; a local operation is not built: a helper operation in a block has been refused at load
since 066 was built, 30bf7f8c9). 066 records no reason but that a helper's own `requires` covered
the cases at hand; hidden names were not the obstacle, since 066 gives a block's operations none.

Decided with the user (2026-12-19): local helpers may be added later, if a program needs them, and
then for operations and rules together, under one rule ("they can be added if needed later, and
that this should be done for both rules and operations"). Recorded in proposal 066 §5, question 2.

**What a helper can reach today** (MEASURED 2026-12-19 on df64891b3's build; the programs are in
`docs/measurements/077-s3b/block-helpers/`, `run.sh` and `after.txt`). `Box[T]` provides
`Pick[Box[T]] :- Pick[T]` in a block, and `q(?x) :- Pick[Box[Letter]].pick(?x)`:
- At an unconditional block a helper rule works in the block (`helper-apart`: `q` answers `red`)
  and in the sort (`helper-in-sort`: `q` answers `red`).
- At a conditional block only a MEMBER reads the condition: `rule pick(?x) :- Pick[T].pick(?y),
  ?x <=> box(v: ?y)` answers `box(v: b)` (`cond-member-reads`). Without the bracket it is refused,
  "no requirement of the clause covers this goal".
- A helper reads it nowhere. In the block, `rule inner(?y: T) :- Pick[T].pick(?y)` is refused, "a
  sort's type bracket on `Pick.pick` in a rule body is not read", and without the bracket as the
  member is. In the sort, the same two refusals, with a guard `Pick[T = T]` or without. As a generic
  rule outside the sort, `rule inner[A](?y: A) :- Pick[T = A], Pick.pick(?y)`, the member's call
  `inner(?y)` is refused, "the clause declares none, and a rule takes no dictionary it does not
  declare", with a guard `Pick[T = T]` in the member's body or without.
- An operation has no such gap: a helper operation outside the block states its own `requires`,
  and a member's call fills it (066 §5, question 2).
- A `SortDomain` condition is read no better. `step` in `wi_v69ps_s3b_check_member_test`, a helper
  of a conditional `SortDomain` block, `rule step(?v, ?n) :- SortDomain[T].fill(?v), fill(?n)`,
  was refused at load: for calling `fill` with no dictionary, and since the refusal below for
  being a helper; with that refusal backed out, the typer refuses its goal, "a sort's type bracket
  on `anthill.reflect.SortDomain.fill` in a rule body is not read" (MEASURED). (Corrected
  2026-12-19: this line said `SortDomain[T].fill` works in a helper anywhere, citing `step`; it
  never loaded. Every helper rule written in a block in the suite was in a refused program.)
- `internal rule near(red) :- true` in a sort body is a syntax error, so a helper rule written in
  the sort cannot be hidden (`internal-rule`).

So a block's helper rule gives a hidden name, and nothing more. What a helper of either kind would
need, local or not, is the block's condition passed to it; for a rule that is not built.

**Seen on the way, not looked into:** `cond-member-reads` answers `box(v: b)` CONDITIONALLY, on a
leftover `apply_domain(?_, box(v: b), Box[T = ?_], Dictionary(?_, impl: Box))`, with the warning
"the type `Box[T = ?_]` of a typed column is open where its value `box(v: b)` is filled: no citation
passed it, and nothing in the clause fixed it". The member's column is at `Box[T]`, and the dispatch
at `Box[Letter]` does not pass `T`. The same warning is recorded for a column at a parameter's type
that no citation passed (S3b.6b+, `d25`, `d37`); this case, a member of a conditional block, is not.

**Found since (2026-12-19), and built:** not a conditional block's case alone. Any rule member — a
block's rule, or the sort's own rule a `provides` line takes, conditional or not — whose typed
column's type names a type variable got that warning at a call through the spec. Here the column's
type is worked out from the body as `Box[T = ?]`, with a variable of `pick`'s own. It is refused at
load now, and `cond-body-fixed` in `open-column-type/` is the program written as the refusal
advises; see "A rule member's domain, through the spec" below.

### A helper rule in a block, refused (built 2026-12-19)

Decided with the user (2026-12-19): "Refuse them now", to the question "Should a helper rule
written inside a block be refused at load now, as a helper operation is?". A `where` block holds
its spec's members only, for a rule as for an operation (proposal 066 §5 question 2). A rule the
block's spec does not declare is refused at load, and is written in the sort's body:

```anthill
namespace helpers
  sort Pick
    sort T = ?
    rule pick(?x)
  end
  sort Colour
    entity red
    entity green
    provides Pick[Colour] where
      rule near(red) :- true
      rule pick(?x) :- near(?x)
    end
  end
  rule q(?x) :- Pick[Colour].pick(?x)
end
```

Refused: "the `where` block of the provision at …: `Pick` declares no rule `near`. A provision's
block holds that spec's own members (proposal 066); write a helper outside it, in the sort's
body". It loaded before, and `q` answered `red`. With `rule near(red) :- true` written in
`Colour`'s body instead, `q` answers `red` (`helper-in-sort`).

**Where it is asked.** A `SortDomain` block's members are known when the block is admitted:
`fill` and `check`. `Loader::block_refusal` refuses any other name there, before the domain is
derived. Another spec's members are known only at the drain, once every file is in: a spec may be
declared in a later file. `load::file_block_members` refuses a name the spec does not declare
there, before it reads the members. The check of a name written both in the sort and in the block
moved with it, for another spec's block: it is asked at the drain, of a member, after the helper
check. So a helper named like a rule of the sort is refused for being a helper: `helper-both`, the
program of "A block's helper and a rule of the sort, of one name" above, said "`near` is written
both in `helpers.Colour` and in this block", and now says "`Pick` declares no rule `near`". A
`SortDomain` block keeps that check where it is admitted (`both_fill`).

**What went with it.** The refusal of a conditional block's helper that calls a member
(`helper_reaching_a_member`, 077 S2c) is unreachable, and is deleted; so are the taking out of a
refused `SortDomain` block's derived `check` (`take_out_derived_check`), which served only that
refusal, and `KnowledgeBase::written_check_copies_of`, which served only it. A `SortDomain` block
is no job of the drain any more: it had one only for that refusal (`BlockJob`'s doc already said
so). `refuse_block` returns nothing. The comment at `fill_derive::emit_written_check_waits` named
the deleted path, and is reworded.

**Found while building it: a refused block's rules were reported again.** Three sweeps report
what no lowering read: a call's bracket (`check_unconsumed_call_type_args`), a receiver's bracket
(`check_unconsumed_recv_types`) and a `require` goal (`check_unread_require_goals`). A block
refused where it is admitted is never lowered, so each sweep reported what its rules write, a
second error beside the block's refusal. MEASURED with the `refused-rs-*` programs: a helper
calling `anyOf[A = Colour](?x)` drew "call-site type arguments `anyOf[…](…)` are not supported
here"; one reading `SortDomain[T = Colour].fill(?x)`, "a companion receiver's type bracket is not
read here"; one with `require SortDomain[T = Colour]`, "`require` at … states a requirement of a
rule, and is read only as a goal of a rule's body". The fault is older than this step:
`refused-rs-second`, a second `SortDomain` block of one sort, refused for that since 077 S2, drew
the call's error too. Now `Loader::load_rule` records the span of a rule its block's admission
refused, and the three sweeps skip a node inside one (`Loader::in_a_refused_block`).

**Tests.** `wi_v69ps_s3b_line_rule_members_test`: `a_helper_rule_is_written_outside_the_block`
(new; it replaces `a_blocks_helper_may_not_share_a_name_with_the_sorts_rule`, written earlier on
2026-12-19 for the name alone) and `a_refused_blocks_rules_are_not_reported_again` (new).
`wi_v69ps_s3b_check_member_test`: `a_refused_blocks_check_is_taken_out_with_it` becomes
`a_blocks_helper_is_refused_before_its_domain_is_derived`, the same program, one error naming
`step`. `wi_v69ps_provision_rule_members_test`: the rows `L2`, `rest` and `down` name the helper.
`L2`'s block writes only `rule helper(?x) :- true`; it said "the block writes no rule `pick`",
since the helper is asked first. A block that writes `Pick`'s other rules and not `pick` is
`block_no_rule` of the line test.

**Back-outs** (MEASURED 2026-12-19, the 167 tests of `wi_v69ps`, one temporary switch at a time):
- [HR] no helper refused, at either site: 4 tests fail — `a_helper_rule_is_written_outside_the_block`
  (both programs load; `q` answers the block's `red`, and beside the sort's `near` `Colour.near`
  answers `green`: two meanings for one name), `a_refused_blocks_rules_are_not_reported_again`
  (the call and receiver blocks load clean; the `require` one is refused for its `require` alone),
  `a_blocks_helper_is_refused_before_its_domain_is_derived` (refused by the typer at `step`'s
  goal) and `a_block_this_stage_does_not_load_is_refused` (`L2` names `pick`).
- [B] the check of a name written both, off at both sites: 1 test fails,
  `a_member_neither_writes_or_writes_twice_is_refused`, its rows `both` (now asked at the drain)
  and `both_fill` (where the block is admitted), each loading clean.
- [RS] the sweeps read a refused block's rules: 3 tests fail —
  `a_refused_blocks_rules_are_not_reported_again`, `a_blocks_helper_is_refused_before_its_domain_is_derived`
  and `a_block_this_stage_does_not_load_is_refused` (`rest`), each with a second error.

The programs: `docs/measurements/077-s3b/block-helpers/`, `after.txt` (df64891b3, before this step)
and `after-refuse.txt` (after it). Five programs differ: `helper-both`, `helper-apart`,
`rule-outside`, `cond-helper-in-block` and `cond-helper-in-block-nobracket`, each refused now for
its helper, where it loaded or was refused by the typer. The `refused-rs-*` programs are new with
this step.

**Not changed.** A block's member rules keep their own names (`pick#Pick`), reached only through
the provision. A helper rule written in the sort cannot be hidden: `internal rule` in a sort body
is a syntax error. A helper rule cannot be handed a block's condition: only a member reads it.
These are the two things a helper rule would need, outside a block as in it.

**Reviewed** (/code-review high, three findings, all nits). Fixed: the refusal advised writing a
helper in the sort's body, which a helper reading the block's conditions cannot follow; it now
adds "A goal that reads the block's conditions is written in a member's own clause: no helper rule
is handed them". §8.7 was not yet in step: applied since (below). Left: a helper of another
spec's block is refused at the drain, after its rules were lowered, so a fault found while
lowering it is reported beside the refusal, where a `SortDomain` block's helper says one thing.

**Gate** (MEASURED 2026-12-19, on this tree before the review's message fix): `scripts/test.sh`
13 717 / 0 / 26, 36 binaries (13 715 and the 2 new tests); after the fix, the 167 tests of
`wi_v69ps` pass, and `scripts/families.sh` is green.

**The spec text (applied 2026-12-19, "Apply as shown").** Kernel-language §8.7 said: "A rule is a
rule member the spec declares, as `SortDomain`'s `fill` (§5.3), or a helper the block's rules call
(proposal 077)." It now says: "A rule is a rule member the spec declares, as `SortDomain`'s `fill`
(§5.3). A rule the spec does not declare is refused at load, as an operation is. A helper is
written outside the block, in the sort's body. For example, `Pick` declares only `rule
pick(?x)`. If `Colour`'s block writes `rule near(red) :- true` and `rule pick(?x) :- near(?x)`,
the load is refused. If `Colour`'s body writes `rule near(red) :- true`, the block's `pick` calls
it, and `Pick[Colour].pick(?x)` answers `red`." The sentence after it, "Every rule of the block is
the block's own: no name outside the block reaches it.", is kept. The example is `helper-apart`
(refused) and `helper-in-sort` (`q` answers `red`) in `after-refuse.txt`.

The measurements' `after-refuse.txt` was made again after the review's fix to the message.

### A rule member's domain, through the spec (built 2026-12-19)

Decided with the user (2026-12-19). To "Should a rule called through its spec get `T`'s domain
from a written or a hidden slot?": "A written condition". Asked whether `SortDomain` becomes
implicit once every type has one (proposal 077 question 9): it does not — an operation writes
`requires SortDomain[T = X]` (kernel-language §5.3), and a typed column of a rule "IS the
declaration of its requirement" (077 §5) — and the user: "ok, so continue writing in signature".
Then, to "Should the load refuse the program above, and ask for `rule pick(?x: Box[T])` in
`pick`'s head? Or keep loading it, with the conditional answer and run-time warning it gives
today?": "Refuse at load". Beside both: "We should not have runtime check for existence of
SortDomain" — the domain is decided at load.

**The defect.** A call through a spec hands the member the provider's dictionary and nothing
else. A typed column of the member at a type naming the provider's parameter reads that
parameter's `SortDomain`, which a call BY NAME fills from its bracket. Through the spec nothing
filled it:

```anthill
namespace lv
  import anthill.reflect.{SortDomain}
  sort Pick
    sort T = ?
    rule pick(?x)
  end
  sort Letter
    entity a
    entity b
  end
  sort Box[T]
    entity nobox
    entity box(v: T)
    rule pick(?x: Box[T]) :- ?x <=> nobox
    provides Pick[T = Box[T = T]] :- SortDomain[T = T]
  end
  rule q(?x) :- Pick[Box[Letter]].pick(?x)
end
```

`q(?x)` answered `nobox` CONDITIONALLY, `residual: apply_domain(?_, nobox, Box[T = ?_],
Dictionary(?_, impl: Box))`, with the warning "the type `Box[T = ?_]` of a typed column is open
where its value `nobox` is filled: no citation passed it" — in a block's rule and in the sort's own
rule a `provides` line takes, on a conditional provision or not, concrete at the call or through a
requirement (`picks[A]`). The condition `SortDomain[T = T]`, written, changed nothing. It answers
`nobox` now, definitely.

Where the head writes no type, `rule pick(?x) :- ?x <=> nobox`, the column's type is worked out
from the body (0RRQP) as `Box[T = ?]`: `nobox` is a `Box` of any kind, and its `?` is a type
variable of `pick`'s own, not `Box`'s `T` — the rule reads as `rule pick[U](?x: Box[T = U])` does
(MEASURED, `line-own-param`: the two behave alike). No condition at `Box`'s `T` can reach it, and
no bracket either: `rule direct(?x) :- Box[T = Letter].pick(?x)` was refused as a query, "it is
`Box[T = ?U]`, and nothing fixes its `T`". Such a provision is refused at load now.

**Built.**

- `typing::route_member_reads` (`typing/block_members.rs`), at every load, after the routing —
  the last pass that adds a read to a clause: for each rule member
  (`KnowledgeBase::rule_members`), what each requirement read of its relation is handed at a call
  through the spec, in the flat layout `requirement_read_specs` reads, recorded in
  `KnowledgeBase::member_reads` (`MemberRead::Spec`, `Condition(sub)`, `Unrouted`), keyed by the
  member's key (a sort's own rule may answer two specs). A `SortDomain` read at a type over the
  provider's parameters — a typed column's, at its parameter (`domain_param_read_slot`), or the
  clause's implicit read of a type its goals need (`domain_type_read_type`, kernel-language
  §5.3) — is the provision's `SortDomain` condition at that type, compared structurally with each
  condition's (`sort_domain_conditions`): the provider's dictionary's sub at that condition's
  slot (`block_layout`). A block's read of the spec is the provider's dictionary, as before; any
  other read, nothing, as before.
- Refused at load, at the member's head, as `TypeError::Other`: a read at a type the provision
  states no `SortDomain` condition at — a column's ("… its column `?x` is typed at `Box`'s
  parameter `T`. A call through `Pick` hands it the `SortDomain` at `T` only from the provision's
  condition: write `:- SortDomain[T = T]` on the provision") or a goal's ("… and a goal of it
  needs the `SortDomain` at `T`. …", the same line to write; at `Option[T = T]` for a written
  goal `SortDomain[T = Option[T = T]]`, whose domain the rule takes whole, and the line is `:-
  SortDomain[T = Option[T = T]]`); a column whose type has a type variable of the member's own
  ("… has a type variable of `pick`'s own. A call through `Pick` fixes `Box`'s parameters and no
  other type, so nothing hands that variable a `SortDomain`: write the column's type in the head
  with `Box`'s parameters, as `?x: Box[T]`"). A goal's read at a type variable of the member's own
  has its message too, and no program reaches it: such a variable is introduced only in a column's
  type, and the column is refused first (`rule pick[U](?x) :- Wrap[T = U].el(?x)` is "unresolved
  name 'U'"). Not for a clause a sealed load typed or a refused load asserted.
- `KnowledgeBase::lower_apply_member` hands each read what was decided. The sort's own rule
  (`WrittenIn::Sort`) is handed its column's domain; it was handed nothing. A layout that does not
  match the decisions is an error at the dispatch, not a skip.
- `block_members::lowered_goal`: a block's rule whose typed column names the parameter holds the
  parameter at a slot of its frame, and its bracket goal `Pick[T].pick(?y)` names the slot. It was
  not read through the provision's condition, and the program was refused, "a sort's type bracket
  on `lv.Pick.pick` in a rule body is not read" (the `written` program of the investigation). It
  is matched at the slot now (`cond-body-fixed`: `box(v: b)`), so the repair the refusal advises
  loads.

**Measured** (`docs/measurements/077-s3b/open-column-type/`, 35 programs, both files recorded
whole: `before.txt` on ec6afc62f, `after.txt` on this tree). On ec6afc62f every call through the
spec below answered CONDITIONALLY. Now:
- refused, a column with a type variable of the rule's own: `cond-body`, `cond-body-named`,
  `cond-body-eqfirst`, `cond-body-not`, `plain-body`, `with-condition`, `generic`, `line`,
  `no-domain`, `line-inferred`, `line-inferred-cond`, `line-own-param`;
- refused, no condition at the column's or the goal's type: `written-plain`, `line-typed`,
  `goal-param-nocond`, `goal-sd-nocond`, `goal-sd-built` (`direct`, by name, answered in each
  before; the program is refused whole now);
- definite: `line-typed-cond` (`nobox`), `written-plain-fixed` (`nobox`), `cond-body-fixed`
  (`box(v: b)`; refused on ec6afc62f for its bracket at a frame slot), `goal-param` (`box(v: a)`,
  `box(v: b)`, where it was `box(v: ?_)`), `goal-sd-built-cond` (`nobox`), `sortreq-line` and
  `sortreq-block` (`nobox`, `box(v: a)`, `box(v: b)`, where it was one unbound `?_`).
Unchanged: the value in the head (`cond-head`, `plain-head`), a sort with no type parameter
(`no-param`), the calls by name and the threading of an unknown `T` (`thread`, `unknown-t`,
`op-with`), and the refusals of `unknown-t-bare`, `op-without` and `no-domain-sd`. Still
conditional, as before, and not this step's: a column at `Box[Hidden]` (`thread`'s `hiddenBoxes`
and `viaMidHidden`, `typed-head`'s `t`), where `Hidden`, an operation and no constructor, has no
domain — 077 question 9, not built.

**Found on the way, built in the same step** (both the same defect as the column's): a goal's
implicit read — `rule pick(?x) :- Wrap[T = T].el(?y), ?x <=> box(v: ?y)` takes `T`'s domain with
no line written, `find_dictionary(SortDomain[T = ?#2], SortDomain, out: ?#3, domain_type: true)`
as `--mode functor` lists the clause — and a sort-level `requires SortDomain[T = T]`, which
conditions every provision (§8.7) and sits in the provider's dictionary after the spec's own
chain. Through the spec neither was read.

The suite on the change, before its tests were added: `anthill-core` 12 621 / 0 / 9, 13 binaries
(`ANTHILL_TEST_OPT=2`), and with the goal's read 12 627 / 0 / 9 (the 6 tests then written). No test
needed a change.

**Tests**: `wi_v69ps_s3b_member_domain_test`, seven — the sort's own rule and a block's rule
generate every `Box` of the type the call fixes, from the condition's domain (`Letter`'s at
`Box[Letter]`, `Bool`'s at `Box[Bool]`, and through a requirement), every answer definite; a
block's rule reading its `Pick` condition with a typed column; a goal's domain read from the
condition (`Bin`, at `T`; `Jar`, a written `SortDomain[T = Option[T = T]]` at a condition at that
type); a sort-level `requires`, on a line and in a block; the refusals — a column with no condition, on a line and in a block; a goal with no
condition, three forms; a column with a type variable of the rule's own, three forms. Back-outs
(MEASURED 2026-12-19, the 174 tests of `wi_v69ps`, one temporary switch at a time): a
`Condition` read handed nothing fails the four answering tests (an answer, conditional and
unbound); the sort-level `requires` not read fails its test (refused at load); the goal's implicit read not read (handed nothing, refused nowhere) fails the two goal
tests; no own-variable refusal fails its test; no missing-condition refusal fails the column's
and the goal's; no bracket match at a frame slot fails the block's test (the program is refused).
The test `wi_v69ps_s3b_line_rule_members_test` says what the sort's own rule is handed now.

**Not changed.**
- A member's reads of other specs than `SortDomain` are handed what they were: a block's read of
  its own spec, the provider's dictionary; any other — a guard's, or a read of a sort-level
  `requires` in the sort's own rule — nothing. Not looked into: no program measured has one.
- A call by name at a type with no domain still passes the type itself (077 question 9, step 6f).
- The spec's own column is not typed: `rule pick(?x: T)` in `Pick`, which would give each
  provider's column its type from the provision, is refused as a declaration ("the declaration
  reading … is undelivered"). Discussed with the user, not chosen now: a spec whose `pick` is
  untyped would still need the refusal above.

**Reviewed** (/code-review high, six findings): the layout's slot assumed for a provider with two
clauses of the spec — now none is assumed, and the refusal names the provider; the doc of
`MemberRead::Condition` and the refusal's text for a line's member — fixed; the goal arm no program
reaches — said at the arm. Left: a dispatch is an error, not a skip, where a relation's reads
outgrow what the load laid out (a clause with reads asserted after the typer ran; none in the
suite); and a member's reads of specs other than `SortDomain` still handed nothing (older than
this step).

**Gate**, on this tree (MEASURED 2026-12-19): scripts/test.sh 13 724 / 0 / 26, 36 binaries
(13 717 and the 7 new tests); scripts/families.sh green, no verdict moved. No stdlib file changed.

**The spec text (applied 2026-12-19; the user: "Apply as shown").** §8.7, after the paragraph
"A rule written for the spec … takes as many arguments as the spec's rule of that name":

> A call through the spec fixes the provider sort's parameters, and no other type. So a rule
> member's typed column may have no type variable of the rule's own. If it has one, the load is
> refused. The type may be written in the head, as in `rule pick[U](?x: Box[T = U])`. It may also
> be inferred from the body: `rule pick(?x) :- ?x <=> nobox` gives `?x` the type `Box[T = ?]`,
> and that `?` is `pick`'s own. The refusal asks for the type written with the sort's
> parameters, `?x: Box[T]`.
>
> A rule reads the `SortDomain` of its sort's parameter for a typed column, and for a goal that
> needs it (§5.3). A call through the spec reads it from the provision's `SortDomain` condition
> at that parameter. For example, `sort Box[T]` has `entity nobox` and `entity box(v: T)`. It
> writes `rule pick(?x: Box[T]) :- true` and `provides Pick[T = Box[T = T]] :- SortDomain[T =
> T]`. `Letter` has `entity a` and `entity b`. Then `Pick[Box[Letter]].pick(?x)` answers
> `nobox`, `box(v: a)` and `box(v: b)`. If the provision states no such condition, the load is
> refused. A sort-level `requires SortDomain[T = T]` serves as that condition. A goal
> `SortDomain[T = Option[T = T]]` written in the rule reads a condition written at that same
> type, `:- SortDomain[T = Option[T = T]]`.

§5.3, after "This is a hidden column of the rule: each citation fills it at the type it fixes
there.":

> A call through a spec fills it from the provision's `SortDomain` condition (§8.7).

### A clause's own type parameters (built 2026-12-19)

The step decided 2026-12-13 ("Own step, before 6c"): the two older findings `d29`/`d54` and
`spec/one`, measured above ("The older findings of "S3b.6b+ — after the gate", re-measured").
Programs: `docs/measurements/077-s3b/clause-params/` (33 programs, `run.sh`; `before.txt` on
e262e1a28, `after.txt` on this tree). Over `fact vals("i", 1)` and `fact vals("s", "a")`,
`sort Wrap[T] { rule el(?x: T) :- true }` and `rule el2[T](?x: T) :- true`:

1. **A rule's own parameter in a goal's bracket** (`d29`, `d54`). `rule goB[B](?x: B, ?t) :-
   vals(?t, ?x), Wrap[T = B].el(?x)` was refused at load, "unresolved name 'B'", and the
   relation's own bracket, `el2[T = B](?x)`, "a type nothing in it fixes". Now the bracket reads
   the clause's `B` (`Loader`'s rule-body `Expr::Apply` sets `in_goal_receiver_bracket`;
   `typing::caller_slot_at` reads a head-introduced parameter off the frame), and
   `goB[B = Int64](?, ?t)` answers `"i"`. A parameter no column carries, named only by a
   bracket, is refused: no citation passes a `SortDomain` there (`UnheldGoal::OwnParam`, "which
   no column of `goJ` carries … type a column of `goJ` at `B`").
2. **A parameter the body fixes** (`spec/one`). In `sort Fwd[A]`, over `fact opts("o",
   some(value: 1))`, `rule go(?t) :- opts(?t, ?x), Wrap[T = A].el(?x)` read `A` as an ordinary
   variable, bound it to `Option[T = Int64]`, and every citation answered `"o"`,
   `Fwd[A = Int64].go(?t)` too. Every parameter of the clause is rigid now, named by a head
   bound or not (`settle_head_bounds`, `unnamed_clause_params`): refused, "expected A, got
   Option[T = Int64]", as the same body with a column at `A` was.

**The rule fixing 2 led to (decided with the user 2026-12-19).** With `A` rigid, `rule go2(?t)
:- vals(?t, ?x), Wrap[T = A].el(?x)` still loaded: `vals`'s column holds an `Int64` and a
`String`, a value of some type, and `el`'s column at `A` tested it when the clause ran (6b++).
Asked about it, the user: "go() - is untyped, so Wrap[A].el(?x). should raise compile-time
error, that ?x is untyped pass to typed Wrap[A].el(?x:A)"; "i.e. we have no proof that x:A";
and, of the same body under another name, "Refuse go2 too". So a value of some type reaches a
goal's column at a type that names a type parameter of the clause only with a proof the clause
writes (`typing::unproved_at_clause_param`, `Misfit::Unproved`):

| proof | where | example |
|---|---|---|
| a written check | a sort's parameter | `SortDomain[T = A].check(?x)` |
| a bare check under the guard | a rule's own, guarded | `rule goG[B](?t) :- SortDomain[T = B], vals(?t, ?x), SortDomain.check(?x), …` |
| the head's bound | either, and a type built of one | `rule go3(?x: A, ?t) :- …`, `?x: Option[T = A]` |

The check proves the value under another name too (`?y <=> ?x`, `ValueRead::Alias`), and in a
negation (`ScopedGoals::checks`). A value a goal's column at another type also reads is refused
once, for the mismatch (`ValueRead::Misfit`). A column at a type that names no parameter
narrows the value as before (`Wrap[T = Int64].el(?x)` answers `"i"`). The refusal names the
proof to write: "nothing the clause writes proves `?x` has type `A`: a goal's column there tests
it only when the clause runs. To give it the type, check it first, `SortDomain[T = A].check(?x)`,
or declare it in the head, `?x: A`" — the bare check under a guard, the head's bound alone at a
rule's own parameter and at a built type, where a written check is not lowered (an older limit:
"a sort's type bracket … in a rule body is not read").

**Older bugs found on the way, fixed.**

- A written check reached through a citation at a larger type was handed no domain and held of
  every value: `rule goN(?t) :- Fwd[A = Option[T = A]].go(?t)` over `rule go(?t) :- optsTwo(?t,
  ?x), SortDomain[T = A].check(?x)` answered `"o"`, `"so"` and `"i"` at `Fwd[A = Int64]` (and on
  e262e1a28); `"o"` now (`typing::bracket_param_at`). The recursion `poly` of
  `wi_v69ps_s3b6p_implicit_domain_test` answered all four at depth 1.
- A written check beside a head column at the parameter was refused: `rule goA(?a: A, ?t) :-
  vals(?t, ?x), SortDomain[T = A].check(?x)`, "a sort's type bracket on `…SortDomain.check` in
  a rule body is not read" (and on e262e1a28): the bracket held the parameter at a frame slot,
  which `block_members::lower_parameter_check_goal` did not read, nor the typer
  (`constrain_check_test`). It answers `"s"` at `Fwd[A = String].goA("z", ?t)` now.
- A citation that writes no bracket for a parameter only a written check reads named `Wrap`'s `T`
  at `el`'s goal: "type parameter 'T' of `Wrap` is not determined". It names `Fwd`'s `A` now
  (`CarriedMisfit::Unfixed` in `domain_param_citation_route`).

**A check at a parameter takes a value of it (decided with the user 2026-12-19, "A": "refuse go
at load, \"expected A, got Tag\"").** Found while probing. In `sort Fwd[A]`, over `fact
mixed("tag", tag(n: 1))` and `fact mixed("one", 1)`, with `rule colT(?x: Tag) :- true` and a
`sort Marker[T]` with no constructor:

```anthill
rule go(?t) :- mixed(?t, ?x), SortDomain[T = A].check(?x), colT(?x)
rule atM(?t) :- Fwd[A = Marker[T = Int64]].go(?t)
```

loaded, and `atM` answered `"tag"`, though `Marker[T = Int64]` has no values (and on
e262e1a28). The check was typed in the walk, at the parameter's own variable, before the
clause's parameters are rigid, and the body bound `A` to `Tag` with no refusal; at a type with
no domain a check holds of any value (6b++), and the citation was not refused, `?x` being no
value of some type. A first cut typed every check where the goals' columns are typed, at the
rigid parameters, and refused `SortDomain[T = Int64].check("a")` too, which
`wi_v69ps_s3b2_written_type_test_test` and `wi_v69ps_s3b6pp_typer_only_test` hold to be a test
that answers nothing at another type; backed out, and the user asked. Option A, built: a check
AT A PARAMETER OF THE CLAUSE is read where the goals' columns are, at the rigid parameter
(`LatePosition::CheckArg`, `record_check_test`), and a value the clause gives a type of its own
is refused, as at a goal's column — `go` above, "Fwd.A (sort-parameter): expected A, got Tag";
`rule go(?x: Tag, ?t) :- SortDomain[T = A].check(?x), …` and `SortDomain[T = A].check(1)`,
"check._1 (rule-column): expected A, got …"; a bare check under the guard `SortDomain[T = B]`
of a value `?x <=> 1` gives, "expected B, got Int64". At a closed type a check is still a test of
any value (`SortDomain[T = Int64].check("a")` answers nothing), and in a negation a value that
does not fit fixes nothing, as at a goal's column there: `not(SortDomain[T = A].check(?x))` with
`colT(?x)` answers `"tag"` at `Fwd[A = Int64]`, nothing at `Fwd[A = Tag]`. Measured:
`check-other-type` and its control in `docs/measurements/077-s3b/clause-params/`. Test:
`a_check_at_a_parameter_takes_a_value_of_it`; FAILS under [C] (the check typed in the walk, as
before): the first four rows load, and the fifth is refused at `el`'s column.

**Removed:** the "one fault, one refusal" guard on a clause's reliance (`settle_late_positions`),
added earlier in the step for `Fwd15` (`vals(?t, ?x), Wrap[A].el(?x), colT(?x)`, refused for
fixing `A` and its `Marker` citation refused again). The `Misfit` mark covers that case; with the
guard off, every test passes and no program measured differs.

**Tests:** `wi_v69ps_s3b_clause_params_test` (8); the clauses of
`wi_v69ps_s3b6pp_check_at_load_test`, `…_typer_only_test`, `…_provider_chains_test` and
`wi_v69ps_s3b6p_implicit_domain_test` that passed a value of some type to a column at a parameter
write their proof (a check, or the head's bound); `Fwd15`, refused now, is gone from
`…_typer_only_test`. **Back-outs** (MEASURED 2026-12-19, one temporary switch at a time, the 61
tests of the step's seven files):

| switch | fails |
|---|---|
| [L] the loader reads no rule's own parameter in a goal's bracket | 6 |
| [F] `caller_slot_at` reads no head-introduced parameter | 2 |
| [O] a parameter no column names counts as fixed at a citation | 1 |
| [P] no parameter held rigid that no head bound names | 4 |
| [U] every value proved | 2 |
| [A] no `<=>` between variables followed | 2 |
| [M] no mark where a value did not fit a column | 1 |
| [S] a scope's check not carried into its typing | 1 |
| [G] no guard read for a bare check | 1 |
| [K] the typer reads no check's bracket at a frame slot | 1 |
| [D] the lowering reads no check's bracket at a frame slot | 1 |
| [B] `bracket_param_at` off | 5 |
| [N] no `Unfixed` for a check's parameter | 1 |
| [C] a check at a parameter typed in the walk (measured after "A", the ticket's 183 tests) | 1 |
| [E] a goal with no bracket passed nothing for a checked parameter (the ticket's 184 tests) | 1 |
| [H] a column a check narrows not read as a written bound (the ticket's 185 tests) | 1 |
| [W] a refusal not finding the caller's column passed at such a column (the ticket's 185 tests) | 1 |

**Reviewed** (/code-review high, eight findings). Fixed: a check at one parameter was taken as
the proof at another — in `sort Fwd[A]`, `rule go[B](?b: B, ?t) :- vals(?t, ?x), SortDomain[T =
A].check(?x), Wrap[T = B].el(?x)` loaded, the body binding the check's `A` to `B`, and `Fwd[A =
Int64].go[B = Marker[T = Int64]](?, ?t)` answered `"i"`. First fixed in the proof's judge (a
check proving the value at the parameters written in it alone); then "A" (above) typed the check
at the rigid `A`, which refuses the program as the mismatch it is, "expected A, got B" (a row of
`a_check_at_a_parameter_takes_a_value_of_it`), and the judge's comparison, with no test failing
without it, was removed. Fixed: a bare check reads the guard at a
parameter alone — at a closed type typing it could meet a value of another type in the walk,
where a contradiction drops the clause's typing whole. Fixed: the bracket's read computed only
where the goal's stamp is open; a comment rewrapped. Fixed by "A": the check of a value the
clause types otherwise (above). Left: a citation's open slot that is no unwritten sort parameter
still routed nowhere (older); `<=>` in a negation carries no alias, so a check on the other
name there proves nothing (a refusal, not a wrong answer); `walk_clause` builds the frame, with
fresh variables at its non-parameter slots, at each walk.

**Gate**, on this tree (MEASURED 2026-12-19): scripts/test.sh 13 746 / 0 / 26, 36 binaries;
scripts/families.sh green, no verdict moved. No stdlib file changed. Before "A".

**Gate after "A"**, on this tree (MEASURED 2026-12-19): scripts/test.sh 13 747 / 0 / 26, 36
binaries (13 746 and the new `a_check_at_a_parameter_takes_a_value_of_it`); scripts/families.sh
green, no verdict moved. Reviewed (/code-review high, four findings): fixed — a row for a check
in a negation, at `A`, of a value met at `B`, refused; the misfit report written once
(`value_misfit`); no change needed — a value checked at a parameter keeps its type through `<=>`
and a list (measured: `?y <=> ?x, Wrap[T = A].el(?y)` answers `"i"`), and the label "Fwd.A
(sort-parameter)" at `colT(?x)` is HEAD's own for a value at a parameter (`rule go(?x: A, ?t) :-
colT(?x)` reads the same on e262e1a28).

**A rule's goal that fixes nothing for a checked parameter is refused** (found 2026-12-19, while
running the examples of the spec text below on the CLI). The spec's hidden-column example writes
the check now, `rule go(?t) :- vals(?t, ?x), SortDomain[T = A].check(?x), Wrap[T = A].el(?x)`,
and its next sentence says a citation that fixes nothing for `A` is refused, `rule bare(?t) :-
Fwd.go(?t)`. It loaded (and on e262e1a28), and answered each value of `vals` conditionally, "the
type of a typed column is open where its value `1` is checked: no citation passed it". Without
the check, `go` read `A` by its implicit read, and `bare` was refused; with it, the check's slot
(no column carries it) was passed nothing by a goal with no bracket (`domain_param_route`'s
`StampedAt::Open`). An operation's citation was refused already ([N]), and so was a goal with a
bracket. Now refused, in the implicit read's words (`nothing_at_the_goal_fixes`): "`go` takes the
`SortDomain` at `Fwd`'s `A`, and nothing at the goal fixes it: write it in the goal's bracket,
`Fwd[A = …].go(…)`" — in a negation too, and as a query. Not where a column of the relation names
the parameter, the typer's type included: `Wrap.isT(true)` over `rule isT(?x) :- SortDomain[T =
T].check(?x)`, whose check narrows `?x` to `T`, fixes `T` by its argument and answers, as
`wi_v69ps_s3b2_written_type_test_test` holds; a first cut that read the written bounds alone
refused it (MEASURED). Such a column is read as a written bound (below). Measured: `check-unfixed` and its control in
`docs/measurements/077-s3b/clause-params/`. Test: `a_goal_that_fixes_nothing_for_a_checked_
parameter_is_refused`; FAILS under [E] (the refusal switched off), the only one of the ticket's 184.
Reviewed (/code-review high, five findings): fixed — the relation's columns read through the
memoized reader (`rule_goal_columns_unopened`, once per typer run), not walked again at each
goal; a relation whose columns are not read names nothing, so its goal is refused, not passed
nothing in silence (its bracket is the repair either way); the read's kind an enum
(`UnfixedRead`), not words. Fixed by the user's decision (below): the exemption was the
relation's, not the goal's (`viaHolds`). Left: "a sort rule's bracket" in the spec text reads two
ways (approved as shown). Gate on the tree before the review's fixes (MEASURED 2026-12-19): scripts/test.sh
13 748 / 0 / 26, 36 binaries; scripts/families.sh green, no verdict moved.

**A column a check narrows is read as a written bound** (decided with the user 2026-12-19,
"Refuse it too"; kernel-language §5.3, "there, `isT`'s column is `T`", and "The clause never
reads the type off the value"). Over `fact holds(true)` and `fact holds(5)`, `rule viaHolds(?v)
:- holds(?v), Wrap.isT(?v)` answered `true` and `5` (and on e262e1a28): the argument is of some
type, so the goal fixed no `T`, the routing passed the check nothing, and the check read each
value's own type when it ran, holding of every value. A goal with no bracket now puts the
parameter where its column types put the column the check narrows (`column_param_at`, the
column's type from the relation's columns, `rule_goal_columns_unopened`, met with the goal's
stamp as `stamped_param_at` meets a written bound), and the route is the one a written bound's
is (`domain_param_route`'s `at_type`): `Wrap.isT(true)` at `Bool`, passed `Bool`'s dictionary;
`Wrap.isT(?v)`, `?v` of some type or a head column left open, refused as `Wrap.el(?v)` over
`rule el(?x: T) :- true` is, in its words: "`viaHolds` cites `…Wrap.isT` at the type of its
column `?v`, which it leaves open, and holds no `SortDomain` there. A relation reads no type off
a value (proposal 060.1 §9): write the type of `?v` in `viaHolds`'s head". In a negation it is
refused too, in the same words (`checked_column_at_param` finds the column passed at such a column,
as `head_column_at_param` finds one passed at a written bound); a query's goal is left
as it was (`Wrap.isT(?v)` answers conditionally, as `Wrap.el(?v)` does). The spec text says it
already. Measured: `check-narrowed` and its control in `docs/measurements/077-s3b/clause-params/`.
Test: `a_column_a_check_narrows_is_read_as_a_written_bound`; FAILS under [H] (the column not read
as a bound), the only one of the ticket's 185. Reviewed (/code-review high, four findings). Fixed:
where a column names the parameter and the goal's column types pin nothing there, the goal was
passed nothing on the word of a comment that its typing had refused it; it is refused unless its
stamp says so (no program found that reaches it). Added: a column at a type built of the parameter
(`rule isW(?w) :- ?w <=> wrap(v: ?x), SortDomain[T = T].check(?x)`): `Chk.isW(wrap(v: 5))`
answers, `Chk.isW(wrap(v: ?v))`, `?v` of some type, is refused. Measured, no change needed: a
second clause beside the check (`rule isT(5)`) does not hide the column, `Chk.isT(true)` still
answers; `rule wOpen(?w) :- Chk.isW(?w)` loads, generic in `T`, as it does over a declared
`rule elW(?w: Chk[T])`, on HEAD too, and a query of it is refused. Fixed after the review: in a
negation the refusal named no column (a type nothing in the clause fixes) where `el`'s names it.
Gate, on this tree with the review's fixes (MEASURED 2026-12-19): scripts/test.sh 13 749 / 0 /
26, 36 binaries (13 748 and the new test); scripts/families.sh green, no verdict moved.

**Spec text** (kernel-language §5.3; the user, 2026-12-19, "Apply as shown", with A's two
changes). Five passages, each example run on the CLI of this tree before it was written:
1. After "…or a head's bound." in the paragraph on a column of some type: a goal's column at a
   type parameter of the clause is a demand; the clause proves the type with a check at the
   parameter or with the head's bound (`go` refused, its check and head-bound forms answering
   `"i"`); a rule's own `B` by `?x: B`, or the bare `SortDomain.check(?x)` under the guard
   `SortDomain[T = B]`; a type built of a parameter by the head's bound alone; "A value checked
   at one parameter cannot go to a column at another: that is a type mismatch, refused at load";
   a column at a type with no parameter narrows the value (`goI` answers `"i"`).
2. After "`check` narrows its value, as every test does": at a type parameter of the clause, the
   check is the proof a goal's column there needs; its value must then have that type (`go`
   over `mixed` and `colT` refused, "expected A, got Tag"); at a closed type `check` is a test
   of any value, and holds of no value of another type (`SortDomain[T = Int64].check("a")`
   answers nothing).
3. The hidden-column example's rule writes the check: `rule go(?t) :- vals(?t, ?x),
   SortDomain[T = A].check(?x), Wrap[T = A].el(?x)` (its `bare` refused: above).
4. After the `pinned` example: the parameter "is rigid where no column names it too" (`go[B]`
   over `opts`, "expected B, got Option[T = Int64]").
5. After "A goal's bracket may name the clause's own parameter…": a sort rule's bracket may name
   it too (`goB[B = Int64](?, ?t)` answers `"i"`); with no column carrying it and no guard
   bounding it, such a goal is refused (`goJ`), "write a column at `B`".

### 6c.1 — a fact that holds a function value, found at its function type (built 2026-12-20)

Step 6c's added part (user, 2026-12-12, "Add to step 6c"), built before the rest of 6c. Programs:
`docs/measurements/077-s3b/6c/` (`run.sh`; `before.txt` on d8c265847's code, `after.txt` on this
tree): `fn-fact`, `fn-params`, `fn-runtime`, `fn-nested`, `fn-generic`, `tuple-runtime`, and two
older refusals, `fn-sort-guard` and `fn-row-param`. The first six programs there are 6c's other
parts; this step changes none of their answers.

**Before.** No fact that holds a function was found at a function type, written in the goal or
named by a type parameter when the goal runs (`fn-fact`, `fn-params`, `fn-runtime`, `fn-nested`:
every function goal answered nothing). Three causes, read off a print of the keys (temporary,
removed):
1. A fact's key kept its arrow's binders. `fact fholder(h: inc)`, `inc(x: Int64)`, was filed under
   `Arrow(…, binders: [x])`; `FH[E = (Int64) -> Int64].fholder(h: ?w)` looked up an arrow with
   none, and `FH[E = (x: Int64) -> Int64]` found nothing either.
2. A parameter list's labels were compared as written: `add(a: Int64, b: Int64)` was filed under
   `(a: Int64, b: Int64) -> Int64`, which `(Int64, Int64) -> Int64` does not spell, though the
   column test admits `add` there.
3. A goal at a type a type parameter names looked up `Function[A, B, E]`, the spelling a
   `SortDomain` dictionary names, and every fact is filed under an `Arrow`.

**The rule** (`typing::key_type_unnamed`): both keys spell a function type as the column test
relates two function types (kernel-language §4.4), so a goal at a function type selects the
facts whose value a column of that type admits. One arrow with no binders, for an arrow and for
the `Function[A, B, E]` it stands for (read as the unifier reads them, `arrow_parts_extracted`);
a part a `Function` leaves out is a wildcard. The parameters' names are no part of it; a name the
type's own parts read (`Modify[k]`) is read as the parameter it names, by its arrow's depth and
its position (`key_place`). A positional parameter list (`_1.._n`) has a wildcard at each label,
so it meets any labels by position, and a list of labels meets the same labels in the same order
(`positional_labels_wildcarded`). A goal's key is spelled at load (`goal_fact_key_term`), and when
the goal runs it is spelled whole once its dictionaries are read (`resolve::within_fact_type`): an
arrow the clause writes may hold a type a dictionary names (`FH[E = (A) -> Int64]`).

**Found on the way, fixed.**
- The key read when a goal runs took a tuple's dictionary for "any type" (S3.5 kept it so, "S3.4's
  fact keys keep the wildcard", no reason given), and a clause that types no column at the tuple
  checks nothing after the key. Over `fact pholder(h: (1, 2))`, `(1, "x")`, `(a: 1, b: 2)` and
  `5`, `rule goR[A](?t) :- SortDomain[T = A], P[T = A].pholder(h: ?t)` answered all four at
  `goR[A = (Int64, Int64)](?t)`, definitely, where `P[T = (Int64, Int64)].pholder(h: ?t)` answers
  `(1, 2)` (`tuple-runtime`, before and after). With function types read, the same wildcard made
  `goR[A = (Int64, Int64) -> Int64](?t)` answer `inc` and `dbl`. The key reads a tuple's
  components now, as the clause's reading of the dictionary does (`dictionary_named_type`).
- The first cut named a parameter by its position alone, at every depth. `mkW(k) -> (u) -> Unit @
  {Modify[k]}` and `mkU(k) -> (u) -> Unit @ {Modify[u]}` were each found at both types, while the
  column test tells them apart (`fn-nested`). A parameter is named by its arrow's depth too now.
- Found by the review: a row written in a goal's bracket keeps its written order, and a fact's is
  sorted. Over `two(k: Cell[V = Int64]) -> Unit effects {Error, Modify[k]}`, `FH[E = (c:
  Cell[V = Int64]) -> Unit @ {Modify[c], Error}]` found nothing, `{Error, Modify[c]}` found `two`.
  A key's row is put in the order a built row has (`key_row_in_order`); both find `two`.

**Found, not changed** (each the same before and after).
- A generic operation held in a fact is answered at every function type, definitely: over `fact
  fholder(h: idf)`, `idf[T](x: T) -> T`, `FH[E = (Int64, Int64) -> Int64].fholder(h: ?w)` and
  `FH[E = (String) -> String]` both answer `idf` (`fn-generic`). The fact is filed under an open
  key, which every goal's key matches, and nothing after the key tests a function value.
- A lambda written in a fact is filed at `Expr` and found at no function type: `fact fholder(h:
  lambda (u: Int64, w: Int64) -> u + w)` (`fn-generic`).
- A sort rule's goal over facts at the sort's parameter is refused, "the clause holds no
  `SortDomain` there … write the guard, `:- SortDomain[T = _]`"; the guard it asks for does not
  lift the refusal, and the parameter is printed `_` (`fn-sort-guard`: `rule go(?t) :-
  SortDomain[T = A], FH[E = A].fholder(h: ?t)` in `sort Fwd[A]`). A head column at the parameter
  does lift it: `rule go(?t: A) :- FH[E = A].fholder(h: ?t)` answers.
- A column at a function type whose row names its own parameter is refused in a rule body: over
  `rule colKJ(?f: (k: Cell[V = Int64], j: Cell[V = Int64]) -> Unit @ {Modify[k]}) :- true`,
  `rule atColumn(?t) :- vals(?t, ?f), colKJ(?f)` is refused, "a function handed to `m.colKJ`,
  which performs `Modify[T = k]`, and a rule body performs no effect" (`fn-row-param`); a relation
  calls no value it is handed. The same words refuse such a type in a rule's bracket,
  `goR[A = (c: Cell[V = Int64]) -> Unit @ {Modify[c]}](?t)` (measured on this tree only).

**Measured** (`after.txt` against `before.txt`): 23 answers change, every one in the function and
tuple programs. Written in the goal: `(Int64) -> Int64` finds `inc` and `dbl` (and so does `(x:
Int64) -> Int64`); `… @ {Error}` finds `boom` alone; `(Int64, Int64) -> Int64` finds `add`, `plus`
and `pairSum` (`pairSum(p: (Int64, Int64))`, whose one parameter is that tuple); `(a: Int64, b:
Int64) -> Int64` finds `add` and `pairSum`; `(p: Int64, q: Int64) -> Int64` `pairSum` alone;
`(String) -> String` nothing; `Int64` finds `7`, as before. Named by a type parameter, through a
column at it (`go(?t: A)`), an arrow the clause writes around it (`goArrow`) or a guard with no
column (`goR`): the same answers. `mkW` and `mkU` each at its own type; `setK(k, j)` not at `(x:
…, y: …)`, nor at `… @ {Modify[j]}`. The two older refusals read the same before and after.

**Test**: `wi_v69ps_s3b6c_function_keys_test`, 5 tests, each driving the goals above. Back-outs
(MEASURED 2026-12-20, one temporary switch at a time, over the file): [N] a fact filed under its
type as it stands — fails 4 (no function is found); [P] a positional list keeps its labels —
fails 2 (`(Int64, Int64) -> Int64` finds `pairSum` alone; `pairSum` not at `(a: Int64, b: Int64)
-> Int64` through a column); [F] a `Function[A, B, E]` spelled as it stands — fails 1
(`Fwd[A = (Int64) -> Int64].go(?t)` finds nothing); [T] the tuple read as the wildcard — fails 2
(the tuple test's four answers; `goR` answers `inc` and `dbl` at `(Int64, Int64) -> Int64`); [D]
a parameter named by its position alone — fails 1 (`atW` answers `mkW` and `mkU`); [W] the key
read when the goal runs spelled at each dictionary alone — fails 1 (`goArrow` finds `pairSum`
alone at `A = (Int64, Int64)`); [R] a row kept in its written order — fails 1 (`{Modify[c],
Error}` finds nothing). The switches are removed.

**Reviewed** (/code-review high, six findings). Fixed: the row order (above). Recorded, older:
the generic operation, the guard the fact-goal refusal asks for, the column at a function type
whose row names its own parameter (above). Left: a fact's key mints a fresh variable for each
label of a positional parameter list each time it is filed, which a load does (bounded by the
facts the load files); each fact key is walked with a type classification at each node. A second
round before the commit (2026-12-21, the whole uncommitted code, the row order's fix included):
no important finding.

**Gate**, on this tree (MEASURED 2026-12-20): scripts/test.sh 13 755 / 0 / 26, 36 binaries (13 750
and the 5 new tests); scripts/families.sh green, no verdict moved. No stdlib file changed.

### Revising the hidden check — a walk at a boundary is written (discussion, 2026-12-20)

Raised by the user while the rest of 6c (a run-time check for `Map`) was planned: "full traverse
is 'invisible' … if we have full traverse which are on boundary, than we should make operation
explicit", and "077 can't list *every type*. it should be general, and describe the approach for
any code, not for set of known sorts".

**What is hidden today.** A typed column adds two goals the program does not write: the `check`
in front of the body at a call that is not trusted (077 question 8, 2026-11-27; kernel-language
§5.3, "A typed column's tests" and "A typed column is checked where its value enters the typed
program"), and the `fill` after the body (060 §2, "What a typed head means", 2026-09-25). Every
walk is the type's own `SortDomain` code, derived a clause per constructor or written in a block;
a column only calls it. MEASURED on this tree (CLI probes, not kept):

- `rule atI(?t) :- anyL(?t, ?l), isI(?l)`, over `anyL("i", [1, 2])`, `anyL("s", ["a"])` and
  `rule isI(?l: List[T = Int64]) :- true`, answers `"i"`: the hidden `check` walked both lists.
  With the check written, `anyL(?t, ?l), SortDomain[T = List[T = Int64]].check(?l)` answers the
  same.
- `rule anInt(?x: Int64) :- raw(?x)`, over `fact raw(1)` and `fact raw("a")`, answers `1`: the
  hidden `fill` after the body tested `"a"`. `raw(?x), SortDomain[T = Int64].check(?x)` answers
  the same; `rule anyRaw(?x) :- raw(?x)` answers both.
- `rule anyColour(?c: Colour) :- true` answers `red`, `green`, `blue`, the hidden `fill` listing
  them; `rule pair(?m: List[T = Bool]) :- ?m <=> [?, ?]` answers the four lists.

**The rule, as restated to the user** (their direction; the text is shown before anything
changes): the kernel adds no check. A value reaches a typed column only with a proof the load
sees: the caller's own typed column, a part taken out of a proven value, a literal, a
construction of proven parts, a call's declared result, a written check. Where there is none, the
load refuses and names the check to write, `SortDomain[T = X].check(?x)`. What a check walks is
the type's own `SortDomain`, so 077 names no types: question 9's list (a function type, a spec,
an abstract sort, `Set`) and step 6c's (`Set`, `Stream`, `Map`) go. It is the rule of 2026-12-19
for a clause's own type parameter, made the rule for every type.

**Decided (user, 2026-12-20): "fill should list".** A typed head keeps its `fill`: where the call
leaves the value unbound, or a part of it, the head lists the type's values after the body.

Open, asked one at a time:
1. Does the `fill` after the body also test a value the body bound (`anInt` answers `1` today), or
   only list, so that a value the body binds needs a proof as any other (`anInt` refused at load
   until it writes the check)? **DECIDED (user, 2026-12-20): it tests, as today** — "A, so fill do
   also check when we have non-var. Ok, I think current behaviour is ok". MEASURED: `rule
   anIntF(?x) :- raw(?x), SortDomain[T = Int64].fill(?x)`, the hidden goal written, answers `1`, as
   `anInt` does. Asked next: whether "current behaviour is ok" also keeps the `check` in front of a
   body for a value the caller passes (`atI` loads and answers `"i"`), which the revision above
   would refuse at load.
2. A host's result: `junk()`, declared `-> List[Int64]`, returns `cons(head: 5, tail: "junk")`.
   Today `memX(5, junk())` is refuted by the hidden check; under the rule the declared type is the
   proof.
3. A written domain smaller than its type: `isHue(hb)` is refuted today though `hb` is a `Hue`;
   under the rule the literal `hb` is a proof.
4. What `fill` lists at an interface type (asked by the user, "Set is interface type, how
   SortDomain for Set is generated?"). MEASURED today: none is made. A written
   `SortDomain[T = Set[T = Int64]].check(?s)` is refused at load, "`anthill.prelude.Set` has no
   domain … a value typed at it is its provider, which checks it — a test not built yet", and
   `SortDomain[T = HashSet[T = Int64]].check(?s)` is refused, "field `m` of constructor
   `anthill.prelude.HashSet.hashSet` has a type with no `SortDomain`" — `Map`'s. 077 question 9
   (2026-12-05) checks a value at `Set[T = X]` by the domain of the sort that made it, at the type
   its provision maps `Set[T = X]` to, and has `fill` list nothing: "a later load may add a
   provider, and two providers hold one set in two forms". "fill should list" asks it again.
5. How `Map`'s domain is made (asked by the user, "Why SortDomain[Map[K,V]] can't be
   generated?"). The provider can be built from `K`'s and `V`'s, as `List`'s is from `T`'s; its
   code cannot be derived: the derivation writes a clause per constructor, the constructor in the
   head recognising the value and naming its parts, and a map is the host's table, shown `<Map>`
   by the resolver, which no head matches; its parts are reached only through `Map.entries`, and
   `Map.entries(5)` is a fault, not a "no". The refusal says so: "a sort with no constructors has
   no domain when it declares a rule … a test not built yet". Yet `Map` half-treats `empty` and
   `put` as constructors: its laws are written over them (`get(put(?m, ?k, ?v), ?k) <=>
   some(?v)`), and the store writes a saved map as `Map.put(Map.put(Map.empty(), …), …)`
   (`persistence/term_ser.rs`). Two general ways: derive it — a sort whose values the host makes
   names its building operations and the host takes a value apart along them (empty, or the last
   key put and the map without it), so `check` and `fill` are derived as `List`'s are (a `fill`
   building by `put` lists a map twice where a key is put again); or write it by hand in a
   `SortDomain` block in `map.anthill` (a host test that the value is a map, then
   `Map.entries(m)` checked as a `List[Pair[K, V]]`).

**The walk's depth** (asked by the user, "fill also do deep traverse for lists now?", and "Why
n=100 never finished, 100 is a small number"). MEASURED with the release CLI (built 2026-12-18),
the least `--max-steps` that answers: over `fact srcF([1, …, n])` and `fact srcF(["a"])`, `rule
listI(?l: List[T = Int64]) :- srcF(?l)` takes 23, 30, 44, 72, 128, 240 steps at n = 1, 2, 4, 8,
16, 32 — the typed head's `fill` walks every element, 7 steps each — and `rule listU(?l) :-
srcF(?l)` takes 9 at every n. Each element is one search level deeper (`cons`'s clause checks the
tail inside its own), so at the default `--max-depth` of 100 a list of 99 elements is undecided:
"truncated at --max-depth; a missing answer is UNDECIDED". It needs no written type: `rule
src(?l) :- ?l <=> [1, …, 100]` is truncated too, its column inferred `List[Int64]` and checked
(kernel-language §5.3), where `fact srcF([1, …, 100])` answers. A typed rule over that `src` pays
`src`'s walk alone (7 steps an element with the typed head or without). Raised, `--max-depth 300`
answers n = 100 in 0.51 s and `--max-depth 3000` n = 1 000 in 0.95 s, the runs whole; at
n = 10 000 (`--max-depth 30000`) the process aborts, "has overflowed its stack", exit 134. The
user: "Generated List traverse should not touch stack limit"; added as feedback to the open
WI-20261208-JPR49 (native stack per search level), 2026-12-20, with (1) a typed head's `fill`,
(2) a column whose type the load infers, (3) a typed rule calling an untyped one, and the
proposed acceptance: each answers at n = 100 000 under the default `--max-depth`.

**Decided (user, 2026-12-20): "untyped column with no written check -- should be refused at
load."** The user then asked for the design before any further question ("you aks a questions
without specifying a design", "Let at first redesign, … At first - let rewrite outdated part …
Then - what things become problematic"), and named two readings of an untyped rule in a typed
context. The design is `docs/design/060-rewrite.md`: 060's outdated parts rewritten (§1), the rule
the decisions give (§2), what becomes problematic (§3, twelve items, measured in
`docs/measurements/060-rewrite/`), and what is not decided (§5).

Found on the way, not part of this: a query naming nothing is not refused. `anyColour(m.nosuch)`
answers "no solutions", and `anyThing(m.red)` answers `true` (the constructor is `m.Colour.red`).
