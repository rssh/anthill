# RESUME: the two fixes of step 6d that are typing at load (WI-20261127-V69PS)

Work in progress, stopped 2026-12-25 when the session closed. Plan: `docs/design/077-s4-plan.md`,
section 15. This file holds what a later session needs. It states only what was measured; what
is reasoning and was not measured is marked "not measured".

> **FINISHED LATER THE SAME DAY, 2026-12-25, by a second session.** This file is the record of
> the state at the shutdown: its sections 1, 2, 7 and 8 describe that state, and not the present
> one. Since then:
>
> - The tests are written: `rustland/anthill-core/tests/include/wi_v69ps_s4_step6d_typing_test.rs`,
>   18 rows, each naming the back-out that fails it. One of them makes a later load over a rule
>   whose bound an earlier load reduced: the later load is clean and changes nothing, which
>   section 4 had as "not measured".
> - The three back-outs are measured: `backouts.py`, and what it printed in `backouts.txt`. Each
>   fails the rows named for it and no other test of the selection (1154 tests).
> - The reduction's own fault ("no fixpoint in 16 passes") is no longer swallowed:
>   `written_bound_reduced` returns `Result`, and a rule head's sweep and a query each raise it. A
>   bound that the reducer refuses still stands as written (decision 3 of section 4).
> - The doc comment of `expand_rule_head_bound_type_params` says that it also reduces.
> - One more place moves with fix 2: a query's typed variable at a higher-kinded parameter
>   (section 6a). The expansion that fix 2 changes is the one such a variable goes through.
> - `answers-after.txt` is what the final build prints too: `run.sh` was run again and gave the
>   same 86 lines.
> - The cases of section 6 are as they were: not decided, and held by no test row.
> - On `main`, the review of the same day found one fault, and it is repaired: the passes of the
>   reduction stopped where a pass left the kinds of constructor that it found, so three
>   constructors nested in turn (`Without[T = Concat[A = Without[…], …], …]`) kept one. Now the
>   last pass is the one that reduces nothing. A 19th row holds it, and
>   `three-constructors-in-turn.anthill` in this folder is the program, with what the build
>   before the repair answered.
> - `wip-step6d.patch` is no longer in this folder: the change is in the commit that has this
>   note. The patch as it stood at the shutdown is in the history, at 6ed351865.

## 1. Where things are

- **Base commit:** 3e52a097f (`main` when the work stopped).
- **Worktree:** `/home/rssh/packages/rssh/anthill/.claude/worktrees/agent-ad9ce2a04e41c81b9`,
  branch `worktree-agent-ad9ce2a04e41c81b9`. Its commits are local and not pushed:
  a8a242a2f (fix 2), f999bb755 (merge of `main` 3e52a097f, no conflict), 557a23ba2 (fix 1).
  Nothing is uncommitted there.
- **`wip-step6d.patch`** (this folder): `git diff 3e52a097f 557a23ba2`. Four files, 178 lines
  added, 1 removed. Checked: `git apply --check --cached` against a temporary index that holds
  the tree of 3e52a097f succeeds. It was not applied to any working tree.
- **`answers-after.txt`** (this folder): what `run.sh` prints with the debug command line built
  from 557a23ba2.
- **No test is written.** No `scripts/test.sh` run of any kind was made. See section 7.
- **The main tree's product code is not touched.** The harness refuses
  `git -C /home/rssh/packages/rssh/anthill status` for the agent that did this work. Checked
  another way: each of the 1767 files that 3e52a097f tracks under `rustland/` and `stdlib/` has
  that commit's content in the main tree (hashes compared), none is missing, and no file
  outside `rustland/target` is untracked there.

## 2. State of each fix

| fix | written | builds | measured with programs | test rows | back-out measured by a test |
|---|---|---|---|---|---|
| 1: a rule head's column, and a query's typed variable, written with a type constructor is the type it reduces to | yes | yes | yes | none | no |
| 2: a column at a type with a higher-kinded parameter keeps the constructor written there | yes | yes | yes | none | no |

The only "back-out" measured is the comparison of two builds on the same programs: the build
of 3e52a097f (neither fix) against the build with the patch. Fix 2 alone was also measured
(the build of a8a242a2f merged with 3e52a097f, before fix 1 was written): over `run.sh` only
the block of `column-at-a-higher-kinded-parameter` moved.

## 3. What is changed, and why

All in `rustland/anthill-core/src/kb/`.

- **`load.rs`, `expand_unwritten_type_params_named`** (fix 2). One new branch in the loop over a
  type's named arguments: when `constructor_written_bare_at(kb, functor, k, c)` holds, the
  argument stays as written. Before, the expansion gave a type variable to every unwritten
  parameter inside `F = Option` too, so `HK[F = Option]` became `HK[F = Option[T = ?T]]`.
- **`load.rs`, new `constructor_written_bare_at`** (fix 2). True when the written argument is a
  bare sort reference (`Term::Ref`) and `typing::slot_is_higher_kinded(kb, functor, key)` holds.
  An application written there (`F = Option[T = Int64]`) is expanded as before.
- **`load.rs`, `expand_rule_head_bound_type_params`** (fix 1). After the expansion and after the
  projections `x.T` are read, each bound is given to `typing::written_bound_reduced`. A bound
  that reduces is replaced and the rule's bounds are stored again by the code that was already
  there. **Not done:** the doc comment of this function does not yet say that it also reduces.
- **`typing/type_ctor.rs`, new `pub(crate) fn written_bound_reduced(kb, bound: TermId, owner:
  Symbol, sp: SourceSpan) -> Option<TermId>`** (fix 1). It removes aliases from the bound
  (`dealias_type`), reduces it (`written_type_reduced`) and returns the reduced term, or `None`
  when the bound stands as written.
- **`typing/type_ctor.rs`, new private `fn written_type_reduced(kb, ty, ctx, sp, scope) ->
  Result<Option<Value>, TypeError>`** (fix 1). The loop over the constructor family
  (`TYPE_CTORS`) that `apply.rs` runs for a call's return type: at most 16 passes, stops when a
  pass leaves the same kinds of constructor. It calls `reduce_type_ctor_under`, so it knows
  whether anything reduced.
- **`typing.rs`**: `written_bound_reduced` added to the `pub(crate) use type_ctor::{…}` line.
- **`typing/rules.rs`, `typed_query_variable_goals`** (fix 1). After `dealias_type`, the bound
  is replaced by `written_bound_reduced(kb, bound, owner, span)` when that returns one; `owner`
  is the global scope's owner. The goals of the query are built from the reduced bound.

## 4. Decisions taken, and what was ruled out

1. **The reduction runs after the projections of a rule head are read.** So a projection of the
   column (`?l: List[T = r.A]` beside `?r: Concat[A = …, B = …]`) reads the type as it is
   written, and a projection that is an operand (`Concat[A = l.T, …]`) is read first. Measured:
   `c-projection-of-column`, `c-projection-operand` (section 6).
2. **An alias in the bound is replaced by its target before the reduction.** So an operand
   written through an alias reduces, and so does a column typed at an alias of a constructor.
   Measured: `c-alias-operand`, `c-alias-of-ctor`. A bound that does not reduce keeps the term
   it had.
3. **A bound that the reducer refuses stands as written; the load says nothing.** This is what
   the build did before. The instruction for this work was: add no new refusal at load. The one
   place is the `Err(_) => None` arm of `written_bound_reduced`; its comment names the four
   measured programs. **Open for review:** the same arm also takes the loop's own "no fixpoint
   in 16 passes" error, which reports a fault of a constructor and not of a program. No program
   that reaches it was found.
4. **Every constructor of the family is reduced, not only `Concat` and `Without`.** The loop is
   the family's. Measured: `FieldOf`, `Membership`, `Project` at a column reduce
   (`c-other-ctors`), and each column then answers as the same column written at the reduced
   type answers at 3e52a097f (`c-other-ctors-control`).
5. **Fix 2 keeps only a bare sort reference at a higher-kinded parameter.**
6. **Ruled out, because the instruction was not to widen the scope:** reducing the type of an
   entity's field or of an operation's parameter; reducing a constraint's typed variable;
   comparing a constructor with its reduced type inside the typer; refusing a bound that the
   reducer refuses.

**Not measured:** that the sweep changes nothing at a later load. The reasoning is that a
reduced bound holds no constructor, and that a bound which did not reduce in one load does not
reduce in a later one. No run under the two-step or the shared-base recipe was made.

## 5. The programs of this folder: before and after

`answers-before.txt` is the build of 3e52a097f (the same answers as the build of 32d7d2e03).
`answers-after.txt` is the build with the patch. What moved:

| program | before | after |
|---|---|---|
| `column-at-a-type-constructor` | refused at load: "expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)" | loads; `viaC` answers 1 |
| `column-at-a-type-constructor-value-not-known-at-load` | `viaC`: no answer | `viaC` answers 1 |
| `column-at-a-type-constructor-without` | `viaW`: no answer | `viaW` answers 1 |
| `column-at-a-type-constructor-generates` | `colC(?r)`: one answer, no value, on `domain(?_, Concat[…])` | the four values, as `colT(?r)` |
| `column-at-a-type-constructor-nested` | `viaL`: no answer | `viaL` answers 1 |
| `query-variable-at-a-type-constructor` | the query written with `Concat`: no answer | `?r = (x: 1, y: 2), ?n = 1` |
| `column-at-a-higher-kinded-parameter` | refused at load: "left open at this goal: it is `HK[F = Option[T = ?T]]`" | loads; `viaO` answers 1 |

Unchanged: `column-at-the-reduced-type`, `operation-parameter-at-a-type-constructor` (still
refused, the same two errors), `goal-at-a-higher-kinded-parameter`,
`operation-parameter-at-a-higher-kinded-parameter`,
`column-at-a-type-constructor-over-a-type-parameter` (loads, no answer),
`field-at-a-type-constructor`.

## 6. Cases found beside the two fixes

The programs are in the appendix, each with what the two builds print.

**Two programs load at 3e52a097f and are refused with the patch.** In both, a type written with
`Concat` at a place that the patch does not reach meets a column written with the same `Concat`.
Before, both sides were the same unreduced type, the load was clean, and no value could reach
the column. With the patch the column is the reduced type and the other side is not.

- `c-field-to-column`: a field written with `Concat`, taken out by a pattern (`holder(?r)`) and
  given to the column. Before: loads, no answer. After: "type mismatch in colC._1
  (rule-column): expected (x: Int64, y: Int64), got Concat[A = (x: Int64), B = (y: Int64)]".
- `c-op-param-to-column`: an operation's parameter written with `Concat`, given to the column.
  Before: loads. After: "argument binding column `r` has an incompatible type".

A column written at the reduced type refuses the same two programs at 3e52a097f, with the same
messages (`c-field-to-reduced-column`, `c-op-param-to-reduced-column`). So with the patch the
column behaves as the reduced type does today.

**Left as they are (today's behaviour, not changed by the patch):**

- A bound that the reducer refuses loads and answers nothing: one field name on both sides
  (`c-collision`), an operand that is no schema (`c-not-a-schema`), an operand not written
  (`c-missing-operand`), a constructor inside a tuple's field (`c-in-tuple-field`). The
  library's text on `Concat` (`stdlib/anthill/prelude/sort.anthill`) calls the first, the
  second and the last a loud error; that is so at a call's return type, and not at a rule
  head's column.
- A constructor over a type parameter of the rule stays as written: loads, no answer
  (`column-at-a-type-constructor-over-a-type-parameter`; `viaU` of `c-projection-operand`).
- An operation's parameter written with `Concat` is not reduced
  (`operation-parameter-at-a-type-constructor`).
- A field written with `Concat` takes a value of the reduced type, and a pattern reads the
  field's type unreduced (`field-at-a-type-constructor`, `c-field-to-column`).
- A typed variable of a constraint written with `Concat` is refused at load, before and after:
  "type mismatch in c1.r (rule-bound): expected Concat[…], got (x: Int64, y: Int64)"
  (`c-constraint`; the same constraint at the reduced type loads, `c-constraint-control`).
  A constraint keeps its variables' types beside its goals; neither changed place reads them.

**Shapes that the patch reduces, beside the programs of this folder** (each loaded and gave no
answer at 3e52a097f): an operand written through an alias (`c-alias-operand`); a column typed
at an alias of a constructor (`c-alias-of-ctor`); a constructor inside a constructor, in both
orders (`c-nested-ctors`; `viaWC` answers 1 and 2, as a column written `(x: Int64)` does at
3e52a097f, `c-nested-control`); a projection as an operand (`viaO` of `c-projection-operand`).

**Refused before and after, with another first message:** `c-generic-to-column` (a rule with a
type parameter inside the constructor gives its variable to the column).

**Refused before, loads with the patch** (the direction the fix intends):
`c-projection-of-column`, `c-rule-to-rule`, `c-body-field`. Each was refused with "expected
Concat[…], got (x: Int64, y: Int64)"; `c-body-field` also with "anthill.prelude.Concat.x: … no
such member".

**Fix 2, more shapes:** nested in a list (`hk-nested`), written positionally (`hk-positional`),
a sort with a second parameter (`hk-two-params`): each was refused and loads with the patch.
The controls stay refused: a value of the other tag (`hk-control`, `hk-nested-control`; the
message now names `HK[F = Option]` where it named `HK[F = Option[T = ?T]]`) and a value of some
type (`hk-some-type`).

## 6a. A query's typed variable at a higher-kinded parameter (found by the second session)

Fix 2 changes `expand_unwritten_type_params_named`, which has two callers: the sweep over rule
heads, and `typed_query_variable_goals`. So a query's typed variable moves too. Measured
2026-12-25, over `sort HK[F[T]] end`, `OptTag requires HK[F = Option]`, `ListTag requires HK[F =
List]`, `fact ho(1, otag(n: 1))`, `fact hs(1, otag(n: 1))` and `fact hs(2, ltag2(n: 2))`:

| the query | the build of 32d7d2e03 (no fix) | with the patch |
|---|---|---|
| `pq.ho(?n, ?x: pq.HK[F = anthill.prelude.Option])` | refused: "the query's typed variable `?x: HK[F = Option]` leaves a type parameter unwritten: its domain is a requirement at an open type, and a query has no caller to pass it; write the type in full" | `?x = otag(n: 1), ?n = 1` |
| `pq.hs(?n, ?x: pq.HK[F = anthill.prelude.Option])` | the same refusal | refused: "type mismatch in hs._2 (rule-column): expected HK[F = Option], got a value of some type: …" |
| `pq.ho(?n, ?x: pq.HK[F = anthill.prelude.List])` | the same refusal, naming `HK[F = List]` | refused: "type mismatch in ho._2 (rule-column): expected OptTag, got HK[F = List]" |

The first row is held by the test
`a_querys_typed_variable_at_a_higher_kinded_parameter_keeps_its_constructor`, which fails with
fix 2 backed out.

## 7. Not done

- **The test file does not exist:** `rustland/anthill-core/tests/include/wi_v69ps_s4_step6d_typing_test.rs`,
  to be registered once in `tests/wi_tests.rs`. Rows planned and not written. Fix 1: a column at
  `Concat` with a value known at load and with one not known at load; `Without`; nested in
  `List`; generation at `Bool` fields equal to the reduced type's four values; a query's typed
  variable; an alias operand; the control at the reduced type. Fix 2: the column holds `otag`,
  refuses `ltag2`, refuses a value of some type; nested in `List`; two parameters; positional.
  Each row is to name its back-out.
- **No back-out was measured by a test.** The back-outs to measure: fix 1 off in the sweep; fix
  1 off at the query's variable; fix 2 off.
- **Not run:** any `scripts/test.sh` selection; the three load recipes; `scripts/families.sh`;
  the check that every include file is registered once; the full gate; `/code-review`.
- **Not measured:** whether an existing test changes its verdict. The existing row
  `a_marker_over_a_higher_kinded_parameter_is_told_apart_by_the_typer`
  (`wi_v69ps_s3b6b_whole_type_test_test.rs`) asserts the message "expected HK[F = Option], got
  ListTag" for a goal; it was not run.
- The doc comment of `expand_rule_head_bound_type_params` (section 3).
- `c-two-columns.anthill` in the worktree's probe folder is not a result: its second column is
  refused by another rule, and it was not used.

## 8. First steps to continue

1. On a clean tree at 3e52a097f (or later, if `git apply --check` still passes):
   `git apply docs/measurements/077-s4/step6d-typing/wip-step6d.patch`.
2. `cd rustland && cargo build -p anthill-cli`. One warning is not from the patch: "value
   assigned to `t` is never read", `kb/load.rs`, in the `mark!` macro; the build of 3e52a097f
   prints it too.
3. `docs/measurements/077-s4/step6d-typing/run.sh rustland/target/debug/anthill` and compare
   with `answers-after.txt`. One run takes about 2.5 minutes with a debug build.
4. Write the test file (section 7) and register it. Run it:
   `cd rustland && scripts/test.sh -p anthill-core --test wi_tests -- wi_v69ps_s4_step6d`.
5. Measure the three back-outs with that selection, restore, and check the diff.
6. The selected runs under the default recipe, `ANTHILL_TEST_FRESH_LOAD=1` and
   `ANTHILL_TEST_TWO_STEP_LOAD=1`; `scripts/families.sh`; the registered-once check; then the
   full gate, `scripts/test.sh`.
7. Decide, with the user, the cases of section 6: the two programs that are now refused, the
   bounds that the reducer refuses, the constraint's typed variable.

A worktree made by `git worktree add` has no generated parser. `tree-sitter-anthill/build.rs`
then calls `npx tree-sitter generate`, which failed there. The agent copied the main tree's
git-ignored `tree-sitter-anthill/src` and `tree-sitter-anthill/bindings` into its worktree.

The probe programs of the appendix are files in the worktree, under
`rustland/target/fork-probes/` (git-ignored; lost when the worktree is removed). `all.sh
BINARY FILE…` there runs `check` on each file and then each `rule via…(?v)` of it as a query.
The base build used for "before" is an export of 3e52a097f under
`rustland/target/fork-baseline/src/` in the same worktree.

## Appendix: the probe programs, and what the two builds print

"before" is the debug build of 3e52a097f, "after" the debug build of 557a23ba2 (the patch). Each program was run once on each build, 2026-12-25, after the last change of the code. The first lines of a block are what `check` prints (`loads` when it prints no error); then each `via…` rule of the program as a query.

### `c-alias-of-ctor`

```anthill
namespace cac
  import anthill.prelude.{Int64, Concat}

  sort XY = Concat[A = (x: Int64), B = (y: Int64)]
  rule colXY(?r: XY) :- true

  fact recs(1, (x: 1, y: 2))
  fact recs(2, 7)
  rule viaXY(?n) :- recs(?n, ?r), colXY(?r)
end
```

before:

```
    loads
  viaXY(?n)
        no solutions
```

after:

```
    loads
  viaXY(?n)
        ?n = 1
      1 solution(s)
```

### `c-alias-operand`

```anthill
namespace cao
  import anthill.prelude.{Int64, Concat}

  sort RowA = (x: Int64)
  rule colAl(?r: Concat[A = RowA, B = (y: Int64)]) :- true
  rule colT(?r: (x: Int64, y: Int64)) :- true

  fact recs(1, (x: 1, y: 2))
  fact recs(2, 7)
  rule viaAl(?n) :- recs(?n, ?r), colAl(?r)
  rule viaT(?n) :- recs(?n, ?r), colT(?r)
end
```

before:

```
    loads
  viaAl(?n)
        no solutions
  viaT(?n)
        ?n = 1
      1 solution(s)
```

after:

```
    loads
  viaAl(?n)
        ?n = 1
      1 solution(s)
  viaT(?n)
        ?n = 1
      1 solution(s)
```

### `c-body-field`

```anthill
namespace cbf
  import anthill.prelude.{Int64, Concat}

  rule colF(?r: Concat[A = (x: Int64), B = (y: Int64)], ?n) :- ?n <=> ?r.x

  fact recs(1, (x: 1, y: 2))
  rule viaF(?m) :- recs(?, ?r), colF(?r, ?m)
end
```

before:

```
    error: c-body-field.anthill:4:71: type mismatch in anthill.prelude.Concat.x: expected operation declared on the receiver's sort, got no such member (dot dispatch)
    error: c-body-field.anthill:7:38: type mismatch in colF._1 (rule-column): expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)
  viaF(?m)
      error: c-body-field.anthill:4:71: type mismatch in anthill.prelude.Concat.x: expected operation declared on the receiver's sort, got no such member (dot dispatch)
      error: c-body-field.anthill:7:38: type mismatch in colF._1 (rule-column): expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)
```

after:

```
    loads
  viaF(?m)
        ?m = 1
      1 solution(s)
```

### `c-collision`

```anthill
namespace cco
  import anthill.prelude.{Int64, Concat}

  rule colBad(?r: Concat[A = (x: Int64), B = (x: Int64)]) :- true

  fact recs(1, (x: 1))
  fact recs(2, 7)
  rule viaBad(?n) :- recs(?n, ?r), colBad(?r)
end
```

before:

```
    loads
  viaBad(?n)
        no solutions
```

after:

```
    loads
  viaBad(?n)
        no solutions
```

### `c-constraint-control`

```anthill
namespace ckk
  import anthill.prelude.{Int64, Concat}

  sort Rec
    entity rec(r: (x: Int64, y: Int64))
  end
  fact rec(r: (x: 1, y: 2))

  rule okT(?r: (x: Int64, y: Int64)) :- true

  constraint c2: forall ?r: rec(r: ?r) -: okT(?r: (x: Int64, y: Int64))
end
```

before:

```
    loads
```

after:

```
    loads
```

### `c-constraint`

```anthill
namespace ckc
  import anthill.prelude.{Int64, Concat}

  sort Rec
    entity rec(r: (x: Int64, y: Int64))
  end
  fact rec(r: (x: 1, y: 2))

  rule okT(?r: (x: Int64, y: Int64)) :- true

  constraint c1: forall ?r: rec(r: ?r) -: okT(?r: Concat[A = (x: Int64), B = (y: Int64)])
end
```

before:

```
    error: c-constraint.anthill:11:3: type mismatch in c1.r (rule-bound): expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)
```

after:

```
    error: c-constraint.anthill:11:3: type mismatch in c1.r (rule-bound): expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)
```

### `c-field-to-column`

```anthill
namespace cfc
  import anthill.prelude.{Int64, Concat}

  sort Holder
    entity holder(r: Concat[A = (x: Int64), B = (y: Int64)])
  end

  rule colC(?r: Concat[A = (x: Int64), B = (y: Int64)]) :- true

  fact held(1, holder((x: 1, y: 2)))
  rule viaH(?n) :- held(?n, holder(?r)), colC(?r)
end
```

before:

```
    loads
  viaH(?n)
        no solutions
```

after:

```
    error: c-field-to-column.anthill:11:47: type mismatch in colC._1 (rule-column): expected (x: Int64, y: Int64), got Concat[A = (x: Int64), B = (y: Int64)]
  viaH(?n)
      error: c-field-to-column.anthill:11:47: type mismatch in colC._1 (rule-column): expected (x: Int64, y: Int64), got Concat[A = (x: Int64), B = (y: Int64)]
```

### `c-field-to-reduced-column`

```anthill
namespace cfr
  import anthill.prelude.{Int64, Concat}

  sort Holder
    entity holder(r: Concat[A = (x: Int64), B = (y: Int64)])
  end

  rule colT(?r: (x: Int64, y: Int64)) :- true

  fact held(1, holder((x: 1, y: 2)))
  rule viaH(?n) :- held(?n, holder(?r)), colT(?r)
end
```

before:

```
    error: c-field-to-reduced-column.anthill:11:47: type mismatch in colT._1 (rule-column): expected (x: Int64, y: Int64), got Concat[A = (x: Int64), B = (y: Int64)]
  viaH(?n)
      error: c-field-to-reduced-column.anthill:11:47: type mismatch in colT._1 (rule-column): expected (x: Int64, y: Int64), got Concat[A = (x: Int64), B = (y: Int64)]
```

after:

```
    error: c-field-to-reduced-column.anthill:11:47: type mismatch in colT._1 (rule-column): expected (x: Int64, y: Int64), got Concat[A = (x: Int64), B = (y: Int64)]
  viaH(?n)
      error: c-field-to-reduced-column.anthill:11:47: type mismatch in colT._1 (rule-column): expected (x: Int64, y: Int64), got Concat[A = (x: Int64), B = (y: Int64)]
```

### `c-generic-to-column`

```anthill
namespace cgc
  import anthill.prelude.{Int64, Concat}

  rule colC(?r: Concat[A = (x: Int64), B = (y: Int64)]) :- true
  rule colG[A](?r: Concat[A = A, B = (y: Int64)]) :- colC(?r)

  fact recs(1, (x: 1, y: 2))
  rule viaG(?n) :- recs(?n, ?r), colG[A = (x: Int64)](?r)
end
```

before:

```
    error: c-generic-to-column.anthill:5:59: type mismatch in colG.A (rule-type-parameter): expected A, got (x: Int64)
    error: c-generic-to-column.anthill:8:55: type mismatch in colG._1 (rule-column): expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)
  viaG(?n)
      error: c-generic-to-column.anthill:5:59: type mismatch in colG.A (rule-type-parameter): expected A, got (x: Int64)
      error: c-generic-to-column.anthill:8:55: type mismatch in colG._1 (rule-column): expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)
```

after:

```
    error: c-generic-to-column.anthill:5:59: type mismatch in colC._1 (rule-column): expected (x: Int64, y: Int64), got Concat[A = A, B = (y: Int64)]
    error: c-generic-to-column.anthill:8:55: type mismatch in colG._1 (rule-column): expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)
  viaG(?n)
      error: c-generic-to-column.anthill:5:59: type mismatch in colC._1 (rule-column): expected (x: Int64, y: Int64), got Concat[A = A, B = (y: Int64)]
      error: c-generic-to-column.anthill:8:55: type mismatch in colG._1 (rule-column): expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)
```

### `c-in-tuple-field`

```anthill
namespace ctf
  import anthill.prelude.{Int64, Concat}

  rule colIn(?r: (p: Concat[A = (x: Int64), B = (y: Int64)])) :- true
  rule colOut(?r: (p: (x: Int64, y: Int64))) :- true

  fact recs(1, (p: (x: 1, y: 2)))
  fact recs(2, 7)
  rule viaIn(?n) :- recs(?n, ?r), colIn(?r)
  rule viaOut(?n) :- recs(?n, ?r), colOut(?r)
end
```

before:

```
    loads
  viaIn(?n)
        no solutions
  viaOut(?n)
        ?n = 1
      1 solution(s)
```

after:

```
    loads
  viaIn(?n)
        no solutions
  viaOut(?n)
        ?n = 1
      1 solution(s)
```

### `c-missing-operand`

```anthill
namespace cmo
  import anthill.prelude.{Int64, Concat}

  rule colMiss(?r: Concat[A = (x: Int64)]) :- true

  fact recs(1, (x: 1))
  fact recs(2, 7)
  rule viaMiss(?n) :- recs(?n, ?r), colMiss(?r)
end
```

before:

```
    loads
  viaMiss(?n)
        no solutions
```

after:

```
    loads
  viaMiss(?n)
        no solutions
```

### `c-nested-control`

```anthill
namespace cnk
  import anthill.prelude.{Int64}

  rule colX(?r: (x: Int64)) :- true
  rule colXY(?r: (x: Int64, y: Int64)) :- true

  fact recs(1, (x: 1, y: 2))
  fact recs(2, (x: 1))
  fact recs(3, 7)
  rule viaX(?n) :- recs(?n, ?r), colX(?r)
  rule viaXY(?n) :- recs(?n, ?r), colXY(?r)
end
```

before:

```
    loads
  viaX(?n)
        ?n = 1
        ?n = 2
      2 solution(s)
  viaXY(?n)
        ?n = 1
      1 solution(s)
```

after:

```
    loads
  viaX(?n)
        ?n = 1
        ?n = 2
      2 solution(s)
  viaXY(?n)
        ?n = 1
      1 solution(s)
```

### `c-nested-ctors`

```anthill
namespace cnc
  import anthill.prelude.{Int64, Concat, Without}

  rule colCW(?r: Concat[A = Without[T = (x: Int64, z: Int64), Drop = (z: Int64)], B = (y: Int64)]) :- true
  rule colWC(?r: Without[T = Concat[A = (x: Int64), B = (y: Int64)], Drop = (y: Int64)]) :- true

  fact recs(1, (x: 1, y: 2))
  fact recs(2, (x: 1))
  fact recs(3, 7)
  rule viaCW(?n) :- recs(?n, ?r), colCW(?r)
  rule viaWC(?n) :- recs(?n, ?r), colWC(?r)
end
```

before:

```
    loads
  viaCW(?n)
        no solutions
  viaWC(?n)
        no solutions
```

after:

```
    loads
  viaCW(?n)
        ?n = 1
      1 solution(s)
  viaWC(?n)
        ?n = 1
        ?n = 2
      2 solution(s)
```

### `c-not-a-schema`

```anthill
namespace cns
  import anthill.prelude.{Int64, Concat}

  rule colBad(?r: Concat[A = Int64, B = (y: Int64)]) :- true

  fact recs(1, (y: 1))
  fact recs(2, 7)
  rule viaBad(?n) :- recs(?n, ?r), colBad(?r)
end
```

before:

```
    loads
  viaBad(?n)
        no solutions
```

after:

```
    loads
  viaBad(?n)
        no solutions
```

### `c-op-param-to-column`

```anthill
namespace cop
  import anthill.prelude.{Int64, Relation, Error, Concat}

  rule colC(?r: Concat[A = (x: Int64), B = (y: Int64)], ?n) :- ?n <=> 1

  operation passes(r: Concat[A = (x: Int64), B = (y: Int64)]) -> Relation[T = (n: Int64), E = {Error}] = colC(r)
end
```

before:

```
    loads
```

after:

```
    error: c-op-param-to-column.anthill:6:106: type mismatch in colC.rule (rule): expected supplied arguments that bind the relation's free columns, got argument binding column `r` has an incompatible type (relation `cop.colC`)
```

### `c-op-param-to-reduced-column`

```anthill
namespace cor
  import anthill.prelude.{Int64, Relation, Error, Concat}

  rule colT(?r: (x: Int64, y: Int64), ?n) :- ?n <=> 1

  operation passes(r: Concat[A = (x: Int64), B = (y: Int64)]) -> Relation[T = (n: Int64), E = {Error}] = colT(r)
end
```

before:

```
    error: c-op-param-to-reduced-column.anthill:6:106: type mismatch in colT.rule (rule): expected supplied arguments that bind the relation's free columns, got argument binding column `r` has an incompatible type (relation `cor.colT`)
```

after:

```
    error: c-op-param-to-reduced-column.anthill:6:106: type mismatch in colT.rule (rule): expected supplied arguments that bind the relation's free columns, got argument binding column `r` has an incompatible type (relation `cor.colT`)
```

### `c-other-ctors-control`

```anthill
namespace cok
  import anthill.prelude.{Int64, String, Unit}

  rule colFo(?a: Int64) :- true
  rule colMe(?u: Unit) :- true
  rule colPr(?p: (years: Int64)) :- true

  fact vals(1, 7)
  fact vals(2, "a")
  fact vals(3, (years: 9))
  rule viaFo(?n) :- vals(?n, ?v), colFo(?v)
  rule viaMe(?n) :- vals(?n, ?v), colMe(?v)
  rule viaPr(?n) :- vals(?n, ?v), colPr(?v)
end
```

before:

```
    loads
  viaFo(?n)
        ?n = 1
      1 solution(s)
  viaMe(?n)
        ?n = 3
      1 solution(s)
  viaPr(?n)
        ?n = 3
      1 solution(s)
```

after:

```
    loads
  viaFo(?n)
        ?n = 1
      1 solution(s)
  viaMe(?n)
        ?n = 3
      1 solution(s)
  viaPr(?n)
        ?n = 3
      1 solution(s)
```

### `c-other-ctors`

```anthill
namespace coc
  import anthill.prelude.{Int64, String, Unit, FieldOf, Membership, Project}

  sort Rec
    entity rec(name: String, age: Int64)
  end

  rule colFo(?a: FieldOf[T = Rec, Name = "age"]) :- true
  rule colMe(?u: Membership[T = Unit]) :- true
  rule colPr(?p: Project[T = (name: String, age: Int64), Keep = (years: "age")]) :- true

  fact vals(1, 7)
  fact vals(2, "a")
  fact vals(3, (years: 9))
  rule viaFo(?n) :- vals(?n, ?v), colFo(?v)
  rule viaMe(?n) :- vals(?n, ?v), colMe(?v)
  rule viaPr(?n) :- vals(?n, ?v), colPr(?v)
end
```

before:

```
    loads
  viaFo(?n)
        no solutions
  viaMe(?n)
        no solutions
  viaPr(?n)
        no solutions
```

after:

```
    loads
  viaFo(?n)
        ?n = 1
      1 solution(s)
  viaMe(?n)
        ?n = 3
      1 solution(s)
  viaPr(?n)
        ?n = 3
      1 solution(s)
```

### `c-projection-of-column`

```anthill
namespace cpc
  import anthill.prelude.{Int64, List, Concat}

  rule colP(?r: Concat[A = (x: Int64), B = (y: Int64)], ?l: List[T = r.A]) :- true

  fact recs(1, (x: 1, y: 2))
  rule viaP(?n) :- recs(?n, ?r), colP(?r, [(x: 5)])
end
```

before:

```
    error: c-projection-of-column.anthill:7:39: type mismatch in colP._1 (rule-column): expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)
  viaP(?n)
      error: c-projection-of-column.anthill:7:39: type mismatch in colP._1 (rule-column): expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)
```

after:

```
    loads
  viaP(?n)
        ?n = 1
      1 solution(s)
```

### `c-projection-operand`

```anthill
namespace cpo
  import anthill.prelude.{Int64, List, Concat}

  rule colO(?l: List[T = (x: Int64)], ?r: Concat[A = l.T, B = (y: Int64)]) :- true
  rule colU(?l: List, ?r: Concat[A = l.T, B = (y: Int64)]) :- true

  fact recs(1, (x: 1, y: 2))
  fact recs(2, 7)
  rule viaO(?n) :- recs(?n, ?r), colO([(x: 5)], ?r)
  rule viaU(?n) :- recs(?n, ?r), colU([(x: 5)], ?r)
end
```

before:

```
    loads
  viaO(?n)
        no solutions
  viaU(?n)
        no solutions
```

after:

```
    loads
  viaO(?n)
        ?n = 1
      1 solution(s)
  viaU(?n)
        no solutions
```

### `c-rule-to-rule`

```anthill
namespace crr
  import anthill.prelude.{Int64, Concat}

  rule colC(?r: Concat[A = (x: Int64), B = (y: Int64)]) :- true
  rule colD(?r: Concat[A = (x: Int64), B = (y: Int64)]) :- colC(?r)
  rule colE(?r: (x: Int64, y: Int64)) :- colC(?r)

  fact recs(1, (x: 1, y: 2))
  fact recs(2, 7)
  rule viaD(?n) :- recs(?n, ?r), colD(?r)
  rule viaE(?n) :- recs(?n, ?r), colE(?r)
end
```

before:

```
    error: c-rule-to-rule.anthill:6:47: type mismatch in colC._1 (rule-column): expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)
  viaD(?n)
      error: c-rule-to-rule.anthill:6:47: type mismatch in colC._1 (rule-column): expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)
  viaE(?n)
      error: c-rule-to-rule.anthill:6:47: type mismatch in colC._1 (rule-column): expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)
```

after:

```
    loads
  viaD(?n)
        ?n = 1
      1 solution(s)
  viaE(?n)
        ?n = 1
      1 solution(s)
```

### `hk-control`

```anthill
namespace hkc
  import anthill.prelude.{Int64, Option, List}

  sort HK[F[T]]
  end
  sort OptTag
    entity otag(n: Int64)
    requires HK[F = Option]
  end
  sort ListTag
    entity ltag2(n: Int64)
    requires HK[F = List]
  end

  rule colO(?x: HK[F = Option]) :- true
  rule viaL(?n) :- colO(ltag2(n: 2)), ?n <=> 1
end
```

before:

```
    error: hk-control.anthill:16:25: type mismatch in colO._1 (rule-column): expected HK[F = Option[T = ?T]], got ListTag
  viaL(?n)
      error: hk-control.anthill:16:25: type mismatch in colO._1 (rule-column): expected HK[F = Option[T = ?T]], got ListTag
```

after:

```
    error: hk-control.anthill:16:25: type mismatch in colO._1 (rule-column): expected HK[F = Option], got ListTag
  viaL(?n)
      error: hk-control.anthill:16:25: type mismatch in colO._1 (rule-column): expected HK[F = Option], got ListTag
```

### `hk-nested-control`

```anthill
namespace hknc
  import anthill.prelude.{Int64, Option, List}

  sort HK[F[T]]
  end
  sort OptTag
    entity otag(n: Int64)
    requires HK[F = Option]
  end
  sort ListTag
    entity ltag2(n: Int64)
    requires HK[F = List]
  end

  rule colL(?l: List[HK[F = Option]]) :- true
  rule viaN(?n) :- colL([ltag2(n: 2)]), ?n <=> 1
end
```

before:

```
    error: hk-nested-control.anthill:16:26: type mismatch in cons.head (entity-field): expected HK[F = Option[T = ?T]], got ListTag
  viaN(?n)
      error: hk-nested-control.anthill:16:26: type mismatch in cons.head (entity-field): expected HK[F = Option[T = ?T]], got ListTag
```

after:

```
    error: hk-nested-control.anthill:16:26: type mismatch in cons.head (entity-field): expected HK[F = Option], got ListTag
  viaN(?n)
      error: hk-nested-control.anthill:16:26: type mismatch in cons.head (entity-field): expected HK[F = Option], got ListTag
```

### `hk-nested`

```anthill
namespace hkn
  import anthill.prelude.{Int64, Option, List}

  sort HK[F[T]]
  end
  sort OptTag
    entity otag(n: Int64)
    requires HK[F = Option]
  end
  sort ListTag
    entity ltag2(n: Int64)
    requires HK[F = List]
  end

  rule colL(?l: List[HK[F = Option]]) :- true
  rule viaN(?n) :- colL([otag(n: 1)]), ?n <=> 1
end
```

before:

```
    error: hk-nested.anthill:16:20: the type of `colL`'s column `_1` is left open at this goal: it is `List[T = HK[F = Option[T = ?T]]]`, and nothing fixes its `Option.T` — not its arguments, its bracket, another goal of the clause. A relation reads no type off a value (proposal 060.1 §9): give the argument there a type, or write the column's type in `colL`'s head
  viaN(?n)
      error: hk-nested.anthill:16:20: the type of `colL`'s column `_1` is left open at this goal: it is `List[T = HK[F = Option[T = ?T]]]`, and nothing fixes its `Option.T` — not its arguments, its bracket, another goal of the clause. A relation reads no type off a value (proposal 060.1 §9): give the argument there a type, or write the column's type in `colL`'s head
```

after:

```
    loads
  viaN(?n)
        ?n = 1
      1 solution(s)
```

### `hk-positional`

```anthill
namespace hkp
  import anthill.prelude.{Int64, Option, List}

  sort HK[F[T]]
  end
  sort OptTag
    entity otag(n: Int64)
    requires HK[F = Option]
  end

  rule colP(?x: HK[Option]) :- true
  rule viaP(?n) :- colP(otag(n: 1)), ?n <=> 1
end
```

before:

```
    error: hk-positional.anthill:12:20: the type of `colP`'s column `_1` is left open at this goal: it is `HK[F = Option[T = ?T]]`, and nothing fixes its `Option.T` — not its arguments, its bracket, another goal of the clause. A relation reads no type off a value (proposal 060.1 §9): give the argument there a type, or write the column's type in `colP`'s head
  viaP(?n)
      error: hk-positional.anthill:12:20: the type of `colP`'s column `_1` is left open at this goal: it is `HK[F = Option[T = ?T]]`, and nothing fixes its `Option.T` — not its arguments, its bracket, another goal of the clause. A relation reads no type off a value (proposal 060.1 §9): give the argument there a type, or write the column's type in `colP`'s head
```

after:

```
    loads
  viaP(?n)
        ?n = 1
      1 solution(s)
```

### `hk-some-type`

```anthill
namespace hks
  import anthill.prelude.{Int64, Option, List}

  sort HK[F[T]]
  end
  sort OptTag
    entity otag(n: Int64)
    requires HK[F = Option]
  end
  sort ListTag
    entity ltag2(n: Int64)
    requires HK[F = List]
  end

  fact hs(1, otag(n: 1))
  fact hs(2, ltag2(n: 2))
  rule colO(?x: HK[F = Option]) :- true
  rule viaH(?n) :- hs(?n, ?x), colO(?x)
end
```

before:

```
    error: hk-some-type.anthill:18:37: type mismatch in colO._1 (rule-column): expected HK[F = Option[T = ?T]], got a value of some type: `hs._2` has no type its clauses share, and `HK[F = Option[T = ?T]]` is checked only at load: when the program runs, no test reads a value there; a test at a type with no such part narrows `x` first — a head's bound, `SortDomain[T = X].check`, `<=>` against a construction
  viaH(?n)
      error: hk-some-type.anthill:18:37: type mismatch in colO._1 (rule-column): expected HK[F = Option[T = ?T]], got a value of some type: `hs._2` has no type its clauses share, and `HK[F = Option[T = ?T]]` is checked only at load: when the program runs, no test reads a value there; a test at a type with no such part narrows `x` first — a head's bound, `SortDomain[T = X].check`, `<=>` against a construction
```

after:

```
    error: hk-some-type.anthill:18:37: type mismatch in colO._1 (rule-column): expected HK[F = Option], got a value of some type: `hs._2` has no type its clauses share, and `HK[F = Option]` is checked only at load: when the program runs, no test reads a value there; a test at a type with no such part narrows `x` first — a head's bound, `SortDomain[T = X].check`, `<=>` against a construction
  viaH(?n)
      error: hk-some-type.anthill:18:37: type mismatch in colO._1 (rule-column): expected HK[F = Option], got a value of some type: `hs._2` has no type its clauses share, and `HK[F = Option]` is checked only at load: when the program runs, no test reads a value there; a test at a type with no such part narrows `x` first — a head's bound, `SortDomain[T = X].check`, `<=>` against a construction
```

### `hk-two-params`

```anthill
namespace hk2
  import anthill.prelude.{Int64, Option, List}

  sort Tagged[F[T], A]
  end
  sort OptInt
    entity optInt(n: Int64)
    requires Tagged[F = Option, A = Int64]
  end
  sort ListInt
    entity listInt(n: Int64)
    requires Tagged[F = List, A = Int64]
  end

  rule colT(?x: Tagged[F = Option, A = Int64]) :- true
  rule colA(?x: Tagged[F = Option]) :- true
  rule viaT(?n) :- colT(optInt(n: 1)), ?n <=> 1
  rule viaA(?n) :- colA(optInt(n: 1)), ?n <=> 1
end
```

before:

```
    error: hk-two-params.anthill:17:20: the type of `colT`'s column `_1` is left open at this goal: it is `Tagged[F = Option[T = ?T], A = Int64]`, and nothing fixes its `Option.T` — not its arguments, its bracket, another goal of the clause. A relation reads no type off a value (proposal 060.1 §9): give the argument there a type, or write the column's type in `colT`'s head
    error: hk-two-params.anthill:18:20: the type of `colA`'s column `_1` is left open at this goal: it is `Tagged[F = Option[T = ?T]]`, and nothing fixes its `Option.T` — not its arguments, its bracket, another goal of the clause. A relation reads no type off a value (proposal 060.1 §9): give the argument there a type, or write the column's type in `colA`'s head
  viaT(?n)
      error: hk-two-params.anthill:17:20: the type of `colT`'s column `_1` is left open at this goal: it is `Tagged[F = Option[T = ?T], A = Int64]`, and nothing fixes its `Option.T` — not its arguments, its bracket, another goal of the clause. A relation reads no type off a value (proposal 060.1 §9): give the argument there a type, or write the column's type in `colT`'s head
      error: hk-two-params.anthill:18:20: the type of `colA`'s column `_1` is left open at this goal: it is `Tagged[F = Option[T = ?T]]`, and nothing fixes its `Option.T` — not its arguments, its bracket, another goal of the clause. A relation reads no type off a value (proposal 060.1 §9): give the argument there a type, or write the column's type in `colA`'s head
  viaA(?n)
      error: hk-two-params.anthill:17:20: the type of `colT`'s column `_1` is left open at this goal: it is `Tagged[F = Option[T = ?T], A = Int64]`, and nothing fixes its `Option.T` — not its arguments, its bracket, another goal of the clause. A relation reads no type off a value (proposal 060.1 §9): give the argument there a type, or write the column's type in `colT`'s head
      error: hk-two-params.anthill:18:20: the type of `colA`'s column `_1` is left open at this goal: it is `Tagged[F = Option[T = ?T]]`, and nothing fixes its `Option.T` — not its arguments, its bracket, another goal of the clause. A relation reads no type off a value (proposal 060.1 §9): give the argument there a type, or write the column's type in `colA`'s head
```

after:

```
    loads
  viaT(?n)
        ?n = 1
      1 solution(s)
  viaA(?n)
        ?n = 1
      1 solution(s)
```

