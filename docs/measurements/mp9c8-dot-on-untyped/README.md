# A dot on a variable with no type: the count before the refusal

Ticket `WI-20261105-MP9C8`. Counted 2026-12-30 on `ed1a9a7f8` with the counting build
`count.patch`: each dot in a goal (of a rule, a constraint or a contract) whose receiver has no type
after the load has typed the goal. These are the goals that the load is to refuse.

| programs | rules |
|---|---|
| the standard library | 0 |
| the examples | 1: `position_distance_sq` in `examples/webots-modelling/lf1/safety_common.anthill` |
| the bundle of `anthill-todo` | 0 |
| the test suite, 14 166 tests | 13 rules more, in 12 programs of the tests; one of them is run by the command line |

The run with the counting build: 14 166 passed, 0 failed, 26 ignored.

`examples/guardians` was not loaded as one program: it holds files that the load is meant to refuse.
Its folder `lib` was, and the tests load the rest.

## The rules of the tests

| rule | test file |
|---|---|
| three copies of `position_distance_sq` (`test.smt_gen.common`, `qfnra_field`, `wi681`) | `cross_namespace_inline_test`, `qfnra_field_access_test`, `wi681_desired_position_test` of anthill-smt-gen |
| `fx` in `test.fheek.ctor` | `wi_fheek_inlined_names_test` of anthill-cli |
| `dist`, `loose`: the tests that hold today's behaviour | `wi1056_rule_body_type_check_test`, `wi282_rule_body_dot_test` |
| `a`, `b` in `k7.point` | `wi_8k7w0_dot_call_type_args_test` |
| `inner`, in two programs | `wi_a3fy2_rule_body_type_receiver_test` |
| `r` in `test.wi0h77h` | `wi_0h77h_some_coercion_by_type_test` |
| `useOd`, `g` | `wi_wf14z_clause_typed_as_a_whole_test` |

Every one is a dot on a variable. No test has the other case for which the load leaves such a dot
alone, the constructor `Expr.dot_apply` of `anthill.reflect` written as data in a goal.

## The robot example

With `?p1: Pose, ?p2: Pose` written in `position_distance_sq`, `anthill prove --dry-run` on `lf1`
refuses four proofs: `safety_max_distance` and `safety_min_distance` of `gps`,
`safety_bounded_excursion_transponder` and `safety_no_collision_transponder` of `transponder`, each
with "the bound of `?var_4` has no SMT sort". The generator reads the fields of these variables
already; it refuses only the written type, for the solver has no sort for an entity
(`seed_bounds`, anthill-smt-gen). `z3` is not installed on this machine: the generated text can be
compared here, and the proofs cannot be run.

## Beside the count

A dot in a rule HEAD is a pattern, also where its receiver has a type: over `dot-in-a-rule-head.anthill`
`headTyped(product(id: 1, price: 2), ?r)` answers the dot itself and not `1`. So does another
computation there: `rule inc(?x: Int64, ?x + 1) :- true` answers `add(1, 1)` for `inc(1, ?r)`. The
ticket is about goals, and does not change it.
