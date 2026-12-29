# What stage 4 refuses: the count before the build

Counted 2026-12-29 on the code of stage 3 (`864e3efc4`), with the counting build `count.patch`: each
type of a typed variable of a rule or of a query, and each type passed for a type parameter, is asked
the requirements of its sort, of the sorts inside it and of its fields.

| programs | types refused |
|---|---|
| the standard library | 0 |
| the examples, and the bundle of `anthill-todo` | 0 |
| the test suite, 14 080 tests | 68 tests hold one, in 20 files (`files.txt`) |

The run with the counting build: 14 080 passed, 0 failed. Of the 68, about 25 are already tests of a
refusal, or their operation holds the requirement: the count does not read what an operation holds.

Most of the others have a sort that requires a marker, or a sort with no type parameter, which no
sort provides: `sort Tag requires Marker[Int64]`, `enum Square requires Figure`. An operation that
builds `tag(1)` is refused there before the stage too. Each of these programs has a provider now.

Not counted: a requirement with a name, `requires O: WeakOrd[T]`. It is a parameter of the type, and
the type writes its provider.
