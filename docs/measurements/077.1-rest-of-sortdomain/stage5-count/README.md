# What stage 5 changes: the count before the build

Counted 2026-12-29 on the code of stage 4 (`b5d906a62`), with the counting build `count.patch`: each
field of a constructor whose type leaves a type argument out, or writes `?` or a variable there.

| programs | such fields |
|---|---|
| the standard library | 0 |
| the examples, and the bundle of `anthill-todo` | 0 |
| the test suite, 14 096 tests | 170 tests have one, in 50 files (`files.txt`) |

The run with the counting build: 14 096 passed, 0 failed.

Decided after this count, 2026-12-29: a field keeps its meaning of kernel-language §5.2, a value at any
type argument, so none of these tests changes. See "Stage 5" of `docs/design/077.1-build-plan.md`.
