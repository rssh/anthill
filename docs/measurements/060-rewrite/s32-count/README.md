# Stage S3.2 of proposal 060: what the refusal refuses

2026-12-31. The ticket is `WI-20261221-KRBX3`. The refusal is that of proposal 060, §2 and §3: a value
whose type is not proven is not passed at a typed column of a rule, a typed field of an entity, or a
parameter or the result of an operation; and a new variable is not an argument of an operation. It is
built in `refusal.patch`, behind the switch `S32`: `S32=refuse` refuses, `S32=count:<file>` writes each
finding to a file and changes no verdict. Without the switch nothing changes.

`known.anthill` has the examples of the proposal and some more, 39 rules; the refusal gives each the
verdict that the proposal says. `rewrites.anthill` has each kind of finding beside its rewrite.

## The count

| where | rules to change |
| --- | --- |
| library | 6 |
| examples | 0 |
| `anthill-todo` | 0 |
| tests | 2 275 of 9 750, in 2 190 tests |

The six rules of the library need types in their heads: two rules of `realizes_effect` and two of
`effect_overlay` (`some(?p: String)`), `provides_when_at_slot` (`some(?Slot: Symbol)`), and
`Int64.induction` (`?lo`, `?hi`). The older counts left out the argument of a constructor.

The tests, by what a rule needs. A rule may be in more than one line.

| cause | rules | the rewrite |
| --- | --- | --- |
| the rule passes on a variable of its head that has no type | 1 833 | write the type in the head |
| the value comes from a rule or a fact with no written type | 247 | write its type, if it is a variable of the head or of a constraint; else narrow it |
| a new variable is an argument of an operation | 295 | write the goal that gives the value first; `?k <=> 3` for `?k = 3` |
| a dot on such a variable | 37 | write the type in the head |

- 1 744 rules have the first cause alone. For 1 452 of them the load finds each type, so a script can
  write it. The other 292 have no type that the load finds: each needs a type parameter or a type
  chosen by hand.
- 101 are laws whose head is an operation (`rule lem: gte(…) :- …`), most with the third cause.
- 55 are constraints. `forall ?x: tag(?x) -: ?x > 0` over `fact tag(1)` is refused, and
  `forall ?x: tag(?x: Int64) -: ?x > 0` loads.
- How many tests state the behaviour that the refusal ends, and so need a new statement and not a
  rewrite, is not counted. The list in `../types-step/README.md` names some.

Not read by the refusal yet: a goal whose relation is a variable, `?P(?x)`.

Measured with `scripts/test.sh` under `S32=count:…`: 14 224 passed, 0 failed.

## After the rules were changed

2026-12-31, all tests. The six rules of the library and those of the tests have their types, or
narrow the value. With the refusal on: 14 178 passed, 65 failed. One of the 65 was corrected after
the run, and one (`wi968_builtin_registration_names_test`) fails only because the run is made in a
copy of the tree. The other 63 pass only with stage S4 (`waits.md`): a typed column of a called rule still
tests and fills there, so with its type written an endless type is listed without end, or a goal that
waits answers in another order. They have no type written until then.

