# Trial: a rule counts as an operation, so the rules a sort declares are in its dictionary

The report of a background trial of 2026-12-27, run in a checkout of its own at commit
40c039273. Nothing of it is in the main tree, and nothing is committed.

Each statement below is the trial's own measurement, unless it is marked READ. Checked from the
main checkout, 2026-12-27: the patch file is there (9 files, 712 lines, the same checksum as the
copy here), and the trial's checkout has 8 changed files and one new file. Nothing else is
checked from the main checkout. `/code-review` was not run on the patch.

Files beside this report:

| file | what it holds |
|---|---|
| `rule-is-operation.patch` | the whole change, the new test file included |
| `progs/` | the programs: `t1` to `t4`, `value`, `ret`, `p1` to `p26` and their variants |
| `final-table.txt` | what the build before and the build with the change answer for each program |
| `backouts.txt` | the back-out measurement |
| `final-runs.txt` | the test runs |

## 1. Verdict

- The fix is small: 29 added code lines and 1 changed, in 4 product files. With doc comments it
  is 101 added and 20 removed lines in 6 files.
- The fix itself is one condition: a sort has no dictionary only if its chain declares no
  operation and no rule (`typing::sort_class`). Alone it gives T1, T2 and T3 and moves no control.
- Three additions followed, each found by a probe program and by no test:
  1. the rule is read of a sort only, not of a namespace (4 lines);
  2. a later load's rule on a sealed sort is refused, as a later load's operation is (13 lines);
  3. a sort that no sort provides and that declares a rule with no clause is not its own provider
     (12 lines). This one is a choice that keeps the old verdicts: question 1.
- Finished as a change of the build: T1 to T3 answer as wanted, and T4 did not move. The whole
  suite: 13 958 passed, 3 failed, 26 ignored. All 3 hold the old answer on purpose.
  `scripts/families.sh` is ok.
- Not finished as a change of the language: the 3 tests and the spec are not edited, and five
  questions are open (section 5).

## 2. The change

Paths are under `rustland/anthill-core/`.

| file | what changed |
|---|---|
| `src/kb/typing/provision.rs` | `sort_class`: a sort is without a dictionary only if its chain declares no operation and no rule. New `sort_chain_declares_a_rule`, which asks it of a sort only: without it, a census over the suite found 620 namespaces and 12 sorts given a dictionary by a rule alone |
| `src/kb/typing/synth.rs` | `own_dictionary_of_unprovided_sort`: a sort that no sort provides is refused as its own provider if it declares a rule with no clause. Without it, `tag(n: 1)` over `sort Tag requires Classical` loaded, and `Dictionary.instance[Classical]()` gave a value |
| `src/kb/typing/sealed.rs` | `sorts_a_later_load_moves` reads the clauses stored since the seal too. Without it, a later load's `namespace anthill.prelude.Time.Clock rule extra(?x) :- true end` loaded |
| `src/kb/load.rs` | an accessor, `SealedDeclarations::rule_slots()` |
| `src/kb/fill_derive.rs`, `src/kb/typing/rules.rs` | comments only |
| `tests/include/rule_is_operation_class_test.rs` | new: 8 tests, registered once in `tests/wi_tests.rs` |
| `tests/include/wi_9bkz4_sealed_bodies_test.rs` | one case added: a later load's rule on a sealed sort |

## 3. The four programs, before and after

| | before | with the change |
|---|---|---|
| T1: `Dictionary.instance[SortDomain[Colour]]()` | refused: "nothing in `SortDomain`'s chain declares an operation, so it has no dictionary" | loads; it gives `Colour`'s provider |
| T2: the same over a program's `sort Pick[T] rule pick(?x) end` | refused, the same sentence | loads; `viaPick(?x)` gives `red` |
| T3: `f(red)` over `operation f(x: SortDomain[Colour]) -> Int64 = 1` | loads; 1 | refused at load: "expected SortDomain[T = Colour], got Colour" |
| T4, the control: typed rules | `anyC` gives red, green; `viaDupT` gives [true, true], [false, false] | the same |

`h(3)` over `h(x: Additive[Int64])` is refused with the same sentence before and after.

What else moved, as a consequence:

- `rule r(?x: SortDomain) :- true` is refused, and `?x: SortDomain.T` loads. Before it was the
  reverse.
- An entity field, a list element, a constant and a result typed at a spec of rules refuse a
  provider's value too.
- `Dictionary.instance[SortDomain[X]]()` gives a value for `List[Colour]`, `Int64`, `Bool`, a sort
  with a written domain, a tuple and a function type.
- A provider that a program hands over is used: over two providers of `Pick[Colour]`, the handed
  one answers `green`, the default one `red`.
- A sort of rules whose rules all have clauses, that no sort provides, is its own provider.
- A sort with no member of its own that requires a sort of rules (`sort Logic requires Classical
  end`, then `sort Tag requires Logic`) loads where it was refused.
- A later load's rule in a sealed sort with no operation and no domain is refused.

Unchanged: a sort with only a labelled equation or a constraint; a sort that provides a spec of
rules at itself through a `where` block.

## 4. Tests

All runs went through `rustland/scripts/test.sh`.

- The focused set, 381 tests (the new file and the tests named `wi_v69ps`, `wi_2ksaa`,
  `wi_9bkz4`): 378 passed, 3 failed, under each of the three load recipes.
- The full run: 13 958 passed, 3 failed, 26 ignored. That is the 13 953 of before and the 8 new
  tests.
- `scripts/families.sh`: ok, no verdict file changed.
- The crash of `wi_tests` with signal 11 did not happen in any of the 6 full runs.

The 3 failing tests hold the old answer on purpose, and are not edited:

1. `wi_2ksaa_dictionary_instance_test::dictionary_instance_refuses_what_has_no_dictionary`: its
   cases for `Constructive` and `Classical` expect "declares an operation, so it has no
   dictionary". The new answer is still a refusal, with another sentence: "nothing provides
   `Constructive`, and its rule `conjunction_elim_l` has no clause to run".
2. The same file, `a_constant_is_refused_where_dictionary_instance_is`: the same two cases for a
   constant.
3. `wi_v69ps_s3b_one_domain_per_sort_test::a_value_of_a_sort_with_a_domain_is_a_sortdomain_value`:
   its program is refused with 7 errors, each a value of a sort at a position typed `SortDomain`.

Back-outs, over the 381 tests:

| backed out | which tests fail |
|---|---|
| the class counts rules | 6 of the 8 new tests and the new case of `wi_9bkz4`; the 3 old-answer tests pass |
| the sort-only check | the 3, and `a_namespace_that_holds_a_rule_has_no_dictionary` |
| the refusal in `synth.rs` | the 3, and `a_sort_whose_declared_rule_has_no_clause_is_no_provider_of_itself` |
| the later-clause read in `sealed.rs` | the 3, and the new case of `wi_9bkz4` |

The control `the_typed_rules_answer_as_before` passes under every one, by design.

## 5. Not done, and the five questions

Not done: the 3 old-answer tests and all spec and proposal text; `/code-review`; scaland (READ:
no reader of a sort's class there); the oracle controls; any time measurement (READ: the new read
in `sealed.rs` walks every clause stored since the seal at each later load); a search of the
sources for programs of the forms of questions 2 and 3.

### Question 1. A sort that declares a rule with no clause, and that no sort provides: is it its own provider?

```anthill
namespace p1
  import anthill.prelude.{Int64}
  import anthill.logic.Classical.{Classical}
  sort Tag
    requires Classical
    entity tag(n: Int64)
  end
  operation mk() -> Tag = tag(n: 1)
end
```

READ: `anthill.logic.Classical` declares `excluded_middle`, `contradiction` and
`double_negation`, each with no clause, and no sort provides it.

| | answer |
|---|---|
| before the fix | refused: "no impl provides anthill.logic.Classical.Classical" |
| "no", as built | refused, as a sort whose operation has no body is: "its rule `contradiction` has no clause to run". Every verdict of before is kept |
| "yes", measured with the one-condition build | loads; `mk()` gives `tag(n: 1)`, and `Dictionary.instance[Classical]()` gives a value |

In every build, `rule em(?p) :- Classical.excluded_middle(?p)` loads and has no answer.

### Question 2. Does a rule with a column typed at the sort itself give a sort values of its own, as an operation that receives on the sort does?

```anthill
namespace p15
  import anthill.prelude.{Int64}
  sort Shape
    rule round(?s: Shape) :- false
  end
  sort Circle
    entity circle(r: Int64)
    provides Shape
  end
  operation f(x: Shape) -> Int64 = 1
  operation g() -> Int64 = f(circle(r: 1))
end
```

| | answer |
|---|---|
| before | loads; `g()` gives 1 |
| as built | refused twice: at `f(circle(r: 1))`, "expected Shape, got Circle"; and at the rule's own variable, "a rule variable is typed `p15.Shape`, a sort with a dictionary and no parameter" |
| with `operation area(s: Shape) -> Int64` in place of the rule | loads before and after; `g()` gives 1 |
| "yes" (not built) | loads as before: the class would read the typed columns of a sort's rules |
| "no" | stays refused; such a rule is written outside the sort, and that form loads before and after |

### Question 3. Does a provision of a spec of rules at the sort itself give the sort values of its own?

```anthill
namespace p12
  import anthill.prelude.{Int64}
  sort Pick[T]
    rule pick(?x)
  end
  sort H
    provides Pick[H]
    rule pick(?x) :- false
  end
  sort G
    entity g
    provides H
  end
  operation f(x: H) -> Int64 = 1
  operation viaG() -> Int64 = f(g)
end
```

| | answer |
|---|---|
| before | loads; `viaG()` gives 1 |
| as built | refused: "expected H, got G" |
| the same provision written as a block, `provides Pick[H] where rule pick(?x) :- false end` | loads before and after. So with the change the two spellings of one provision answer differently |
| the analog with an operation | loads before and after |

### Question 4. Is a spec of rules a "marker" for a goal of a rule body?

Another reader of the build, not the class. Not changed.

```anthill
namespace p22
  import anthill.prelude.{Int64}

  sort Pick
    sort T = ?
    rule pick(?x)
  end

  sort Holder
    sort U = ?
    requires Pick[T = U]
    operation get(x: U) -> Int64 = 1
  end

  rule names(?x, ?n) :- ?n = Holder.get(?x)
end
```

| | answer |
|---|---|
| before and after | loads |
| with a spec of an operation in place of `Pick` | refused: "element `T = p22b.Holder.U` is unconstrained at this call site; this is a RULE-body goal" |
| "no marker", measured with a temporary switch that is not in the patch | `p22` is refused with that sentence; the whole suite gives the same 13 958 passed and 3 failed |

### Question 5. Is a rule with no clause a member that a provider must supply before a call of the spec's other operations?

Also another reader, not changed.

```anthill
namespace p25
  import anthill.prelude.{Int64}
  sort Pick[T]
    rule pick(?x)
    operation one() -> Int64 = 1
  end
  sort Van
    entity van
  end
  operation f() -> Int64 = Pick[T = Van].one()
end
```

| | answer |
|---|---|
| before and after | loads; `f()` gives 1, though no sort provides `Pick[Van]` |
| with `operation show(x: T) -> Int64`, no body, in place of the rule | refused: "`p25b.Van` provides no `p25b.Show`" |
| "yes" (not built, not measured) | `p25` is refused as its operation analog is |

## 6. Spec sentences that change

Nothing is edited. Line numbers are of `docs/kernel-language.md` at 40c039273.

1. §8.2, line 7227, wrong with the change: "or nothing in its chain declares an operation
   (`sort KVStore { sort K = ?  sort V = ? }`, `anthill.cli.Main`, `anthill.logic.Classical`), so
   there is nothing a dictionary of it could hold". Proposed: "an operation or a rule", and
   `anthill.logic.Minimal` as the third example.
2. §8.2, line 7226, incomplete: the sentence on an abstract sort with a dictionary. Proposed
   after it: a rule is an operation (§5.3), so a sort with no constructors that declares only
   rules has a dictionary too: `anthill.reflect.SortDomain`, `anthill.logic.Classical`, a
   program's `sort Pick[T] rule pick(?x) end`; a position typed `SortDomain[T = Colour]` takes
   `Colour`'s provider and refuses a `Colour` value, as a position typed `Additive[T = Int64]`
   refuses `3`.
3. §8.2, line 7229, depends on question 1: "A sort with a dictionary that nothing provides is its
   own provider … one of whose operations has nothing to run is refused."
4. Line 8410, depends on question 4: "a marker spec — one declaring no operations at all, such as
   `Eq`".
5. §5.3, lines 3396 to 3400: consistent already ("A rule is an operation, one that returns a
   `Relation`").
6. `docs/proposals/074-typeclass-instance-is-a-dictionary.md` §2: the table rows at lines 146 and
   147 and the sentences at lines 151 and 153 say "no operation"; each becomes "no operation and
   no rule", and `Constructive` and `Classical` move to the row of sorts with a dictionary.
7. Not spec: the doc of `SortDomain.fill` in `stdlib/anthill/reflect/reflect.anthill`, "A RULE,
   not an operation"; and `docs/design/077-s3b-check-member.md`, lines 7037 to 7038, which records
   the old answer.
