# Operation-call model: worked examples

## Status

Companion to [`operation-call-model.md`](./operation-call-model.md) (the design). **Rewritten
2026-12-16 against the running code**: every program below loads, runs, and answers what is shown;
each call's class and the dictionaries it carries were read off the typer's stamps on the loaded body
(`node_occurrence::visit_classifications`, and the occurrence accessors `parent_bundle_dict`,
`classified_dispatch`, `op_dicts`), and are printed as terms. Nothing here is
sugared by hand.

The previous version described the retired arena representation (`construct_requirement`,
`RequirementSlot`), a `sort_ops_table` dispatch rule and a pre-`provides` surface (`fact Eq[…]` as a
provision, `?A` type parameters, `\x ->` lambdas); `operation-call-model.md` §17 records what
replaced each. Its phantom-type example is dropped — a sort with no `requires` takes no dictionary,
which every example below shows for its plain calls. The old text is in git history:
`git show 9e3dd64d0:docs/design/operation-call-model-examples.md`.

## Conventions

- **Classes** are `CallClass` variants (design §6.2). `PinNow` is a plain call of an implementation whose sort
  has no `requires`; `ConcreteApplyWithin` a call of a known operation carrying a dictionary;
  `DeferToRequirement` a spec operation dispatched through a requirement slot of the enclosing
  frame; `DeferToDictionary` one dispatched through a dictionary expression evaluated where it runs.
- **Where a call's dictionary rides**: a call into a sort that `requires` carries the sort's
  **parent bundle**, `Dictionary(<the sort's requirements>…, impl: <the sort>)`; a spec operation the
  typer pinned carries its **dispatch** dictionary over the provider; an operation's own `requires`
  ride its **`op_dicts`** stamp, one per requirement.
- **Requirement parameters** are named: `__req_self` is the dictionary a body was entered with; an
  operation's own requirement is `__req_<spec>` (`__req_monad`). A body reads them by `var_ref`.
- **Member**, **implementation** and the other terms are the design's (design, Terms).
- Each program sits in a `namespace ex.eN` with `import anthill.prelude.{Int64, Bool, …}`; the
  wrappers are omitted below.

---

## Example 1 — A sort that `requires` a spec, two providers

```anthill
sort A
  sort T = ?
  operation foo(x: T) -> Int64                 -- a spec operation, no body
end
sort B
  sort T = ?
  requires A[T = T]
  operation bar(x: T) -> Int64 = A.foo(x) + 100
end
sort Red
  entity red
end
sort Blue
  entity blue
end
sort C1
  provides A[T = Red]
  operation foo(x: Red) -> Int64 = 1
end
sort C2
  provides A[T = Blue]
  operation foo(x: Blue) -> Int64 = 2
end
operation useRed() -> Int64 = B.bar(red)        -- 101
operation useBlue() -> Int64 = B.bar(blue)      -- 102
```

What the typer chose:

| call | class | dictionary |
|---|---|---|
| `A.foo(x)` in `B.bar` | `DeferToRequirement`, slot 0 | the frame's slot for `A[T = T]` |
| `+ 100` in `B.bar` | `PinNow` → `Int64.add` | — |
| `B.bar(red)` in `useRed` | `ConcreteApplyWithin` → `B.bar` | parent bundle `Dictionary(Dictionary(impl: C1), impl: B)` |
| `B.bar(blue)` in `useBlue` | `ConcreteApplyWithin` → `B.bar` | parent bundle `Dictionary(Dictionary(impl: C2), impl: B)` |

Entering `B.bar` binds `__req_self` to the bundle and the `A` slot to its `sub(0)`; `A.foo(x)` then
runs the implementation `C1` (or `C2`) supplies for it (design §5): its member `C1.foo` (or `C2.foo`). One body serves every caller; only the
dictionary differs.

## Example 2 — A default body that calls a sibling

```anthill
sort Eqv
  sort T = ?
  operation eqv(a: T, b: T) -> Bool
  operation neqv(a: T, b: T) -> Bool = Bool.not(Eqv.eqv(a, b))   -- a default
end
sort IntEqv
  provides Eqv[T = Int64]
  operation eqv(a: Int64, b: Int64) -> Bool = PartialEq.eq(a, b)
end
operation diff() -> Bool = Eqv.neqv(1, 2)                         -- true
```

| call | class | dictionary |
|---|---|---|
| `Eqv.neqv(1, 2)` in `diff` | `ConcreteApplyWithin` → `Eqv.neqv` (the default; `IntEqv` supplies none) | dispatch `Dictionary(impl: IntEqv)` |
| `Eqv.eqv(a, b)` in `Eqv.neqv` | `DeferToDictionary` | `var_ref(__req_self)` |

The default is entered **with** the dictionary of `Eqv[T = Int64]` (design §5.2, `defaulted_call_target`), and
its sibling call dispatches through the dictionary it was entered with: `IntEqv.eqv`.

## Example 3 — A diamond

```anthill
sort A
  sort T = ?
  operation foo(x: T) -> Int64
end
sort B
  sort T = ?
  requires A[T = T]
  operation useB(x: T) -> Int64 = A.foo(x)
end
sort C
  sort T = ?
  requires A[T = T]
  operation useC(x: T) -> Int64 = A.foo(x) * 10
end
sort IntA
  provides A[T = Int64]
  operation foo(x: Int64) -> Int64 = x + 1
end
operation main() -> Int64 = B.useB(1) + C.useC(1)                  -- 22
```

| call in `main` | class | dictionary |
|---|---|---|
| `B.useB(1)` | `ConcreteApplyWithin` | `Dictionary(Dictionary(impl: IntA), impl: B)` |
| `C.useC(1)` | `ConcreteApplyWithin` | `Dictionary(Dictionary(impl: IntA), impl: C)` |

Both sides reach `A` at `Int64` through the one provider the search answers (kernel-language §8.7);
the two `Dictionary(impl: IntA)` children are equal values (design §2.2).

## Example 4 — Two requirements of different specs

```anthill
sort Same
  sort T = ?
  operation same(a: T, b: T) -> Bool
end
sort Less
  sort T = ?
  operation less(a: T, b: T) -> Bool
end
sort Pick
  sort T = ?
  requires Same[T = T]
  requires Less[T = T]
  operation smaller(a: T, b: T) -> T =
    if Same.same(a, b) then a else if Less.less(a, b) then a else b
end
sort IntSame
  provides Same[T = Int64]
  operation same(a: Int64, b: Int64) -> Bool = PartialEq.eq(a, b)
end
sort IntLess
  provides Less[T = Int64]
  operation less(a: Int64, b: Int64) -> Bool = a < b
end
operation main() -> Int64 = Pick.smaller(5, 3)                    -- 3
```

| call | class | dictionary |
|---|---|---|
| `Same.same(a, b)` in `smaller` | `DeferToRequirement`, slot 0 | — |
| `Less.less(a, b)` in `smaller` | `DeferToRequirement`, slot 1 | — |
| `Pick.smaller(5, 3)` in `main` | `ConcreteApplyWithin` | `Dictionary(Dictionary(impl: IntSame), Dictionary(impl: IntLess), impl: Pick)` |

The sub-dictionaries follow `Pick`'s `requires` in declaration order (design §2.3), and the body's two
calls read slots 0 and 1 by the names the frame expansion gave them.

## Example 5 — An operation's own requirement, recursion, lambdas (the stdlib `Monad`)

`anthill.prelude.Monad[M[T]]` declares `pure`, `flatMap` and `map`; `Option` provides it.

```anthill
operation mapM[F[T], A, B](f: (A) -> F[B], xs: List[A]) -> F[List[B]] requires Monad[M = F] =
  match xs
    case nil -> Monad.pure(nil)
    case cons(h, t) ->
      Monad.flatMap(f(h), lambda y -> Monad.flatMap(mapM(f, t), lambda ys -> Monad.pure(cons(y, ys))))
operation pos(x: Int64) -> Option[Int64] = if x > 0 then some(x) else none
operation allPos() -> Option[List[Int64]] = mapM(pos, [1, 2, 3])      -- some([1, 2, 3])
operation notAllPos() -> Option[List[Int64]] = mapM(pos, [1, -2, 3])  -- none
```

| call | class | dictionary |
|---|---|---|
| every `Monad.pure` / `Monad.flatMap` in `mapM`, inside the lambdas too | `DeferToRequirement`, slot 0 | — |
| `mapM(f, t)` (the recursion) | `ConcreteApplyWithin` → `mapM` | `op_dicts[0] = var_ref(__req_monad)` — the caller's own, forwarded |
| `mapM(pos, [1, 2, 3])` in `allPos` | `ConcreteApplyWithin` → `mapM` | `op_dicts[0] = Dictionary(impl: Option)` |
| `pos` passed as `f` | `EtaOpRef` (no dictionary: `pos` requires nothing) | — |

Three things this shows:

- **An operation's own `requires`** rides the call's `op_dicts` stamp, not a parent bundle: `mapM`
  belongs to no sort that `requires` anything.
- **Recursion forwards** the frame's requirement (`var_ref(__req_monad)`); no dictionary contains
  itself (design §2.2).
- **A lambda runs in its creation scope** (design §10.1): the calls inside `lambda y -> …` and
  `lambda ys -> …` read `mapM`'s `Monad` slot, which the closure captured where it was made, though
  `Option.flatMap` applies it.

## Example 6 — A conditional provision, one level

```anthill
sort Desc
  sort T = ?
  operation describe(x: T) -> Int64
end
sort IntDesc
  provides Desc[T = Int64]
  operation describe(x: Int64) -> Int64 = x
end
sort Box
  sort T = ?
  entity box(v: T)
end
sort BoxDesc
  sort E = ?
  provides Desc[T = Box[T = E]] :- Desc[T = E] where
    operation describe(x: Box[T = E]) -> Int64 = Desc.describe(x.v) + 100
  end
end
operation one() -> Int64 = Desc.describe(box(v: 5))                -- 105
```

The implementation, `BoxDesc`'s member `describe`, is written in the provision's `where` block: a provision's conditions are in scope only for
the operations written there (proposal 066); written beside the provision, `BoxDesc.describe` is refused
at load ("whose `Desc` evidence is a condition of `provides Desc[…] :- … where … end`").

| call | class | dictionary |
|---|---|---|
| `Desc.describe(box(v: 5))` in `one` | `ConcreteApplyWithin` `Desc.describe` → `BoxDesc.describe`, resolved tree `BoxDesc[IntDesc]` | dispatch `Dictionary(Dictionary(impl: IntDesc), impl: BoxDesc)` |
| `Desc.describe(x.v)` in `BoxDesc.describe` | `DeferToRequirement`, slot 0 | the condition `Desc[T = E]` — the provider half (design §2.3) |

## Example 7 — A conditional provision, nested

The same program:

```anthill
operation two() -> Int64 = Desc.describe(box(v: box(v: 5)))        -- 205
operation viaReq[X](x: X) -> Int64 requires Desc[T = X] = Desc.describe(x)
operation three() -> Int64 = viaReq(box(v: box(v: 5)))             -- 205
```

| call | class | dictionary |
|---|---|---|
| `Desc.describe(box(v: box(v: 5)))` in `two` | `ConcreteApplyWithin` → `BoxDesc.describe`, tree `BoxDesc[BoxDesc[IntDesc]]` | `Dictionary(Dictionary(Dictionary(impl: IntDesc), impl: BoxDesc), impl: BoxDesc)` |
| `Desc.describe(x)` in `viaReq` | `DeferToRequirement`, slot 0 | — |
| `viaReq(box(v: box(v: 5)))` in `three` | `ConcreteApplyWithin` → `viaReq` | `op_dicts[0]` = the same three-level dictionary |

The chain's depth is the type's nesting depth; one body of `BoxDesc.describe` runs at every level,
each time with the level's dictionary as `__req_self` and its child as the condition's slot.

## Example 8 — One spec at two types

```anthill
sort Less
  sort T = ?
  operation less(a: T, b: T) -> Bool
end
sort IntLess
  provides Less[T = Int64]
  operation less(a: Int64, b: Int64) -> Bool = a < b
end
sort Rank
  entity rank(n: Int64)
end
sort RankLess
  provides Less[T = Rank]
  operation less(a: Rank, b: Rank) -> Bool = a.n > b.n
end
sort Pair2
  sort A = ?
  sort B = ?
  requires Less[T = A]
  requires Less[T = B]
  entity pr(a: A, b: B)
  operation before(p: Self, q: Self) -> Bool =
    if Less.less(p.a, q.a) then true else Less.less(p.b, q.b)
end
operation main() -> Bool = Pair2.before(pr(a: 1, b: rank(n: 3)), pr(a: 1, b: rank(n: 2)))   -- true
```

| call | class | dictionary |
|---|---|---|
| `Less.less(p.a, q.a)` | `DeferToRequirement`, slot 0 | — |
| `Less.less(p.b, q.b)` | `DeferToRequirement`, slot 1 | — |
| `Pair2.before(…)` in `main` | `ConcreteApplyWithin` | `Dictionary(Dictionary(impl: IntLess), Dictionary(impl: RankLess), impl: Pair2)` |

Two requirements of one spec at two substituted sorts are two slots; each call is attributed to the slot
whose substituted sort its argument is at.

## Example 9 — A provider supplying apart at two substituted sorts

```anthill
sort Tag
  sort T = ?
  operation tag(x: T) -> Int64
end
sort Foo
  entity foo
end
sort Bar
  entity bar
end
sort WT
  provides Tag[T = Foo, tag = WT.tagFoo]
  provides Tag[T = Bar, tag = WT.tagBar]
  operation tagFoo(x: Foo) -> Int64 = 1
  operation tagBar(x: Bar) -> Int64 = 2
end
operation viaReq[X](x: X) -> Int64 requires Tag[T = X] = Tag.tag(x)
operation go() -> Int64 = viaReq(foo) + 10 * viaReq(bar)            -- 21
```

| call in `go` | dictionary (`op_dicts[0]`) |
|---|---|
| `viaReq(foo)` | `Dictionary(impl: WT, at: SortView(Tag, T: Foo))` |
| `viaReq(bar)` | `Dictionary(impl: WT, at: SortView(Tag, T: Bar))` |

`WT` provides `Tag` at two substituted sorts, `Tag[T = Foo]` and `Tag[T = Bar]`, and binds `tag` apart
at them, so its dictionaries carry the substituted sort under `at` (WI-20261122-CXR5B), and `Tag.tag(x)`
in `viaReq` runs `tagFoo` or `tagBar` by it (design §5.2). A provider at one substituted sort writes no
`at`.

## Example 10 — Requirements in rule bodies

```anthill
sort Less
  sort T = ?
  operation less(a: T, b: T) -> Bool
end
sort IntLess
  provides Less[T = Int64]
  operation less(a: Int64, b: Int64) -> Bool = a < b
end
rule cmp[A](?a: A, ?b: A, ?c) :- Less[T = A], Less.less(?a, ?b, ?c)
rule ints(?c) :- cmp(1, 2, ?c)                                       -- ?c = true
rule outer[A](?a: A, ?b: A, ?c) :- Less[T = A], cmp(?a, ?b, ?c)
rule viaOuter(?c) :- outer(3, 2, ?c)                                 -- ?c = false
```

`cmp` declares its requirement — the introducer `[A]` and the guard `Less[T = A]` (design §8.1). The
goal `cmp(1, 2, ?c)` is at `Int64`, so it passes a dictionary built at load from `IntLess`'s provision;
`outer` declares the same requirement and passes its own on to `cmp` (design §8.2). Without the
guard, `rule outer(?a, ?b, ?c) :- cmp(?a, ?b, ?c)` is refused at load: it declares no `Less`.

---

## What the examples have in common

- **A dictionary is a value**, `Dictionary(sub… , impl: P)` with `at` where the provider supplies
  apart; its children follow the layout (design §2.3), and one substituted sort gives equal values.
- **The typer decides each call's class at load**, and where the dictionary is built: a parent
  bundle for a call into a sort that `requires`, a dispatch dictionary for a pinned spec operation, an
  `op_dicts` entry for an operation's own requirement, a frame slot read for a call through a
  requirement in scope.
- **A body is typed once**; its calls read requirement parameters by name, and only the dictionaries
  its callers pass differ.
- **Which implementation a dispatch runs is resolved when it runs** (design §5.2), from the dictionary's
  provider and substituted sort — the per-call query that the decided direction (design §16.2) moves into
  the dictionary, where a dispatch will read it.
