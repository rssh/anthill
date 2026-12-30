# Stage 5: what a type argument left out in an operation's parameter means

Measured 2026-12-30 on the code of stage 4 (`b5d906a62`).

| program | the code of stage 4 |
|---|---|
| `operation-joins-two-kinds.anthill`: `bags(bs: List[Bag])` over `sort Bag[T]` | loads; the query `twoKinds(?n)` gives `?n = 2`, the length of one list that holds `true` and `3` |
| `operation-joins-two-kinds-parameter-written.anthill`: `bags[T](bs: List[Bag[T]])` | refused at load: "expected Bag[T = Bool], got Bag[T = Int64]" |

By kernel-language §8.1 the two programs mean the same. With the stage built, both are refused, with one message.

With the stage built, 2026-12-30:

| program | the answer |
|---|---|
| `function-parameter.anthill` | `both(intBag)` is refused, "expected Bag -> Int64, got Bag[T = Int64] -> Int64"; `both` and `both(first)` load |
| `prov.anthill` | a list of `Car` and `Bike`, and one of `Car` and `Van`, are refused at `List[Sp]` |
| `provider-gives-the-argument.anthill` | `Car`'s own `provides Sp[Int64]` gives the argument: `countX(cs)` loads; two lists at two arguments are refused |
| `requirement-at-nothing.anthill` | loads: `need([])` over `requires Rank[T]` is asked at `Nothing`, which the one provider of `Rank` answers |
| `requirement-at-nothing-two-providers.anthill` | refused, as `need[Nothing]([])` is: two providers answer, or none |

`hlist.anthill`: a list whose type gives the type of each element, by two type parameters. It loads;
`second(three())` is an `Int64`, `good(?n)` gives 3, and `len(?n)` gives 2. No type argument is left out.

## One type in a result, a `let` and a field: the count

Counted 2026-12-30, with the rule behind a temporary switch.

| programs | refused by the rule |
|---|---|
| the standard library, the examples, the bundle of `anthill-todo` | 0 |
| the test suite, 14 115 tests | 5 tests, all of one program: `let l: List[Num] = [ni(), nf()]`, over `ni() -> Num[Int64]` and `nf() -> Num[Float]` (`wi_fcmja_member_type_value_test`) |

That program is the example `mapNum` of kernel-language §8.2 and T10 of proposal 074.
`list-of-two-nums-hidden-type.anthill` is the same with a sort that hides the type: it loads, and
`ans(?t)` gives `[Int64, Float]`, with the rule and without it.

`result-joins-two-kinds.anthill`: without the rule it loads, and `ans(?n)` gives 2, the length of a
`List[T]` that holds `true` and `3`. With the rule it is refused at the list literal.
