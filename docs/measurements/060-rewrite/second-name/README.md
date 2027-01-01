# A second name of a part with no value

2026-12-31. `SortDomain[T].check(?x)` waits on a part of `?x` that has no value. An untyped rule may
hold a second name of that part, and give it a value of another type. The programs ask whether such
a value comes out, and whether another goal sees it.

`anthill query "m.<rule>(?x)" -p <file>`, before and after the check runs first
(`resolve::SearchStream::wake_bound_goal`):

| Rule | Before | After |
|---|---|---|
| `after5`, `plain`: the part gets `5` | refused | refused |
| `afterT`, `useT`: the part gets a value of its type | the answer | the same |
| `never`: the part gets no value | conditional answer | the same |
| `cutV`, `neg`, `cutSeen`: a `!` or a `not` behind the value | see `false` alone | the same |
| `use5`, `useCode`, `s1`, `s3`, `t4`: an operation waits on the part | the same answers, but the operation ran with `5` | the operation runs with a tested value alone |
| `k4`: `gt` waits before the check | the same answer, but `gt` ran with `"s"` | tested first |
| `d2` (`h.anthill`): a rule waits whose search for the wrong value does not end | the answer, and a cut search | the answer, and a whole search |

Not changed, by the rule: `t3` (`e.anthill`), where the `check` is written after the goal that gives
the value, so it does not wait when the value comes; `h4` (`g.anthill`), where a `fill` waits and no
`check` does.

The first two versions of the programs, and the ones that were refused at load, are not kept.
