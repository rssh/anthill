# The library sort `SortDomainCarrier`: design

Started 2026-12-28, after the ticket WI-20261228-0SEQ1. Decided 2026-12-28: the library does
not get the sort now (2.8), so no library proposal is written. No rule of the language changes.

## 1. What it is for

An interface sort, such as `Stream`, `Set` or `Map`, is a sort whose values are the values of
the sorts that provide it. It provides no `SortDomain` (proposal 077.1 §1). Code that has a
value of an interface type has no name for the sort of that value. So it cannot write the
requirement `SortDomain[…]` of that sort.

`SortDomainCarrier` gives such code the `SortDomain` of the sort of the value. With it the code
can test other values, which have no type, at that sort.

**What it is not for.** It gives no test of a value with no type at the interface type itself:
its operation gets a value that is typed already. So this rule stays refused at load
(proposal 077.1 §2):

```anthill
fact rawList([true])
rule streamFromRaw(?s: Stream[Bool]) :- rawList(?s)     -- refused at load
```

The two ways of proposal 077.1 §2 are for that rule. The rule names a sort that provides
`SortDomain`. Or the rule takes the type as a type parameter and writes the requirement
`SortDomain[S]`. This paragraph is read from the rules, and not run.

## 2. The design

### 2.1 The sort is a typeclass

Decided 2026-12-28: the sort is a typeclass, and the result type of its operation writes no
type argument.

**The rule.** `SortDomainCarrier` is a sort with a dictionary. It has a type parameter `T`, and
one operation. The operation gets a value of `T`, and returns the `SortDomain` of the sort of
that value.

```anthill
sort SortDomainCarrier
  sort T = ?
  operation sortDomain(s: T) -> SortDomain
end
```

Code that is written once, for every type that provides the carrier, writes the requirement
(`countBy` is in 2.5):

```anthill
operation rawLike[S](s: S) -> Int64 effects {Error} requires SortDomainCarrier[S] = countBy(SortDomainCarrier[S].sortDomain(s))
```

**The result type writes no type argument.** The caller gets the `SortDomain` of a sort that it
does not know, and reads that sort as `d.T` (2.5). Proposal 070 §1.3 says of a type argument
that is left out: "In a return, each use opens it". At an interface type `Shape` the result is
the `SortDomain` of the sort of the value, and no `SortDomain[Shape]` exists (programs m4 and
m5). With the result type `SortDomain[T]` the typeclass gives what `requires SortDomain[S]`
gives, and nothing provides it at `Shape` (programs w3, w1 and w2).

**The operation returns a provider that exists already** (2.2 and 2.3). So a sort still has one
domain (kernel-language §5.3).

**The name** is `SortDomainCarrier`, as proposal 077.1 §10 writes it.

### 2.2 A type that provides `SortDomain`

**The rule.** Every type that provides `SortDomain` provides the carrier, with nothing written
by the type. The library has one provision for all of them. Its operation returns the
`SortDomain` of the type.

```anthill
sort ByDomain[T]
  provides SortDomainCarrier[T] :- SortDomain[T] where
    operation sortDomain(s: T) -> SortDomain = Dictionary.instance[SortDomain[T]]()
  end
end
```

`ByDomain` is a name for this file only (6.3). The provision is written on a sort other than
the type that it is about; kernel-language §5.1 has the rule of such a provision. The library
has no provision today that stands at every type.

Measured (programs w6 and w8): the facts are `raw(circle(r: 1))`, `raw(circle(r: 2))`,
`raw(red)` and `raw(7)`. Over a sort `Colour` that writes nothing, `rawLike(green)` gives 1.

### 2.3 An interface sort

**The rule.** An interface sort provides the carrier at itself. It declares an operation of
its own, which each sort that provides the interface sort writes for its own values. The
member of the provision calls that operation.

```anthill
sort Shape
  operation domainOf(s: Self) -> SortDomain
  provides SortDomainCarrier[Shape]
  operation sortDomain(s: Shape) -> SortDomain = Shape.domainOf(s)
end

sort Circle
  entity circle(r: Int64)
  provides Shape
  operation domainOf(s: Circle) -> SortDomain = Dictionary.instance[SortDomain[Circle]]()
end
```

Measured (program w8): `rawLike` gives 2 for a circle typed `Shape`, and 2 for a circle typed
`Circle`.

### 2.4 A sort with a type parameter that provides the interface sort

**The rule.** A sort returns its own `SortDomain`. So it provides the interface sort only where
it provides `SortDomain`. A sort with a type parameter writes that as the condition of its
provision.

```anthill
sort Box[T]
  entity box(v: T)
  provides Shape :- SortDomain[T] where
    operation domainOf(s: Box[T]) -> SortDomain = Dictionary.instance[SortDomain[Box[T]]]()
  end
end
```

Measured (program w9): with the facts `raw(box(v: circle(r: 3)))` and `raw(box(v: 7))` too,
`rawLike` gives 1 for a box of a circle typed `Shape`.

Measured with the sort as an interface sort (section 3), and not again with the typeclass:

- A `Box[Shape]` is no `Shape`, since `Shape` provides no `SortDomain`: `f(box(v: s))` for `s`
  typed `Shape` is refused at load (programs t2 and u4).
- The condition may stand on the sort in place of the provision: `sort Box[T]` with
  `requires SortDomain[T]` (program s5).
- With no condition the body is refused at load, since it needs `SortDomain[T]` (program s1).
- The operation cannot write the requirement itself: it would ask more than the operation of
  the interface sort asks (programs s2 and s3).

### 2.5 How the returned `SortDomain` reaches a rule

**The rule.** An operation with a parameter `d: SortDomain` gets the returned provider. A call
in that operation writes the type argument `d.T`, and `d` is the provider for the requirement
`SortDomain[d.T]` of that call (programs c4 and w8):

```anthill
sort RawAt[X]
  rule at(?x: X) :- raw(?x)
end
operation countAt[X]() -> Int64 effects {Error} requires SortDomain[X] = RawAt[X].at.takeN(9).length()
operation countBy(d: SortDomain) -> Int64 effects {Error} = countAt[d.T]()
```

A rule cannot use the returned `SortDomain` itself (programs c1 and c2). Kernel-language §5.3
says: "Not yet: a spec as the type of a rule's variable."

### 2.6 What needs no carrier

**The rule.** Code that has the type needs no carrier: it writes the requirement
`SortDomain[S]`. For a type that provides `SortDomain`, the carrier gives the same provider
(program w3). A sort with a dictionary, such as `Additive`, may require `SortDomain` at its
type parameter, and code that has the requirement of that sort then has the `SortDomain` too:

```anthill
sort Named
  sort T = ?
  requires SortDomain[T]
  operation code(x: T) -> Int64
end

operation rawOf[X]() -> Int64 effects {Error} requires Named[X] = countAt[X = X]()
```

`rawOf` writes only `Named[X]`, and its call of `countAt` loads. Measured (program k1): over
the facts `raw(red)`, `raw(green)`, `raw(t1)` and `raw(7)`, the call of `rawOf` at `Colour`
gives 2, and the call at `Tri` gives 1.

### 2.7 The interface sorts of the library

Decided 2026-12-28: `Stream`, `Set` and `Map` stay as they are. A program's own interface sort
provides the carrier, as `Shape` does.

**Why.** If an interface sort provides the carrier, each sort that provides the interface sort
does so only where that sort provides `SortDomain` (2.4). `List[T]` would be a `Stream[T]` only
where `T` provides `SortDomain`: a list of functions would be no `Stream`. The library sort
`MappedStream` holds a function, and by proposal 077.1 §1 a sort with a field of a type that
provides no `SortDomain` provides none. So it could not provide `Stream`. This is read from the
rules: proposal 077.1 is not built, and today's build gives a `SortDomain` to a sort with a
field of a function type (program s4).

### 2.8 The library does not get the sort now

Decided 2026-12-28. No program is known that needs the sort.

- For a type that provides `SortDomain`, it gives what the requirement `SortDomain[S]` gives
  (2.6).
- It is new only for a value of an interface type. There it serves code that tests other
  values at the sort of that value (2.3).
- It gives no test of a value with no type at an interface type (section 1).

No rule of the language changes. So a program that needs the sort can write the sort and the
provision itself, as the program w8 does.

A type that hides a type argument (proposal 077.1 §10) might need it: the type of the elements
of such a value has no name either. That proposal is not written.

## 3. Alternatives not taken

| the alternative | why not |
|---|---|
| the sort is an interface sort: `operation sortDomain(s: Self) -> SortDomain`, and an interface sort writes `provides SortDomainCarrier` (programs h3, r1, u3, v1b, v2, v3) | a type that provides `SortDomain` and no interface sort writes two lines itself (program x2), where the typeclass has one provision of the library for all of them. Code that is written once has a parameter `s: SortDomainCarrier`, where the library writes such code with a requirement. Its interface sort is two lines shorter |
| the typeclass with no value: `sort T = ?`, `operation sortDomain() -> SortDomain[T]`. It is the form in which the sort was proposed on 2026-12-27 (programs a1, f1, f2) | it gives what `requires SortDomain[T]` gives (2.6), and at an interface sort nothing provides it: `requires SortDomainCarrier[Self]` names `Shape` itself (program g1) |
| the result type `SortDomain[T]`, or `SortDomain[Self]` in the interface sort | at an interface type the result is not the `SortDomain` of that type (2.1). In a spec, `Self` is the spec, and not the sort that provides it (kernel-language §5.2): each provider is refused at load, since its operation returns the `SortDomain` of its own sort (program m1). `s.Self` is the type that `s` is written with, so it is `Shape` too (proposal 070 §1.5) |
| no sort: each interface sort declares the operation itself (program h2) | an operation could not be written once for every interface sort |
| a sort that provides the carrier provides `SortDomain` through the operation | at a sort that has a `SortDomain` it is a second provider: an exception to "A sort has one domain" (kernel-language §5.3). And a provider is found from a type, while the operation needs a value |
| the interface sort writes `requires SortDomainCarrier` in place of `provides` (programs e1 and w1) | refused at load: nothing provides the carrier at the interface sort |
| `Stream`, `Set` and `Map` provide the carrier | a list of functions would be no `Stream`, and `MappedStream` could not provide `Stream` (2.7) |

## 4. Measured on today's build

2026-12-28, the build of commit 4b0f1a032. The programs are in
`docs/measurements/sortdomain-carrier/`. `run.sh` runs them, and `answers.txt` holds what the
build answers for each.

| the program | today's build |
|---|---|
| h3: the sort as an interface sort (section 3), and an interface sort provides it | loads; 2 for a circle, 1 for a square |
| h2: the interface sort declares `sortDomain(s: Self) -> SortDomain` itself | loads; 2 and 1 |
| h4: h2, and an operation with the result type `SortDomain[Int64]` that returns `Shape.sortDomain(s)` | refused at load |
| r1: h3, and an operation with the parameter `s: SortDomainCarrier`, called with a circle and with a square | loads; 2 and 1 |
| m1: h3 with the result type `SortDomain[Self]` | refused at load: the operation of `Circle` returns `SortDomain[Circle]`, and the line of `Shape` says `SortDomain[Shape]` |
| m4: h3, and a call with the requirement `SortDomain[Shape]` | refused at load: `Shape` has no domain |
| m5: h3, and `Dictionary.instance[SortDomain[Shape]]()` | refused at load: `Shape` has no domain |
| e1: the interface sort writes `requires SortDomainCarrier` in place of `provides` | refused at load |
| q1: h2, where the interface sort writes `requires SortDomain[Self]` | refused at load: `Shape` has no domain |
| t1: the sort as an interface sort; `Box[T]` provides `Shape` with the condition `SortDomain[T]` | loads; `boxOfCircle()` gives 1 |
| t2: t1, and `f(box(v: s))` for `s` typed `Shape` | refused at load |
| s6: h3, and `Box[T]` provides `Shape` with the condition `SortDomain[T]` and a block | loads; 1 for a box of a circle |
| s5: h3, and `sort Box[T]` with `requires SortDomain[T]` | loads; 1 for a box of a circle |
| s1: h3, and `Box[T]` with no condition | refused at load: the body needs `SortDomain[T]` |
| s2: s1, where the operation writes `requires SortDomain[T]` | refused at load: it asks more than the operation of `Shape` |
| s3: s2, with the condition on the `provides` line and no block | refused at load, as s2 |
| s4: h3, and a provider with a field of a function type, which returns `Dictionary.instance[SortDomain[Fn1]]()` | loads |
| u3: the sort as an interface sort, `Shape`, `Circle` and `Box[T]` in one short program | loads; 2 for a circle, 1 for a box of a circle |
| u4: u3, and `f(box(v: s))` for `s` typed `Shape` | refused at load |
| v1b: h3, where `Shape` does not declare the operation again | loads; 2 and 1 |
| v1: u3, where `Shape` does not declare the operation again, and `Box[T]` writes it in the block of `provides Shape` | refused at load: the block holds an operation that `Shape` does not declare |
| v2: u3, the call written `s.sortDomain()` | loads; 2 and 1 |
| v3: u3, the call written `Shape.sortDomain(s)` | loads; 2 and 1 |
| x2: u3, and a sort `Colour` that provides the carrier itself | loads; 1 for `green` |
| w8: the typeclass (2.1 to 2.3): the library part, `Shape`, `Circle`, `Colour` | loads; 2 for a circle typed `Shape`, 2 for a circle typed `Circle`, 1 for `green` |
| w9: w8, and `Box[T]` provides `Shape` with the condition `SortDomain[T]` | loads; 1 for a box of a circle |
| w6: the typeclass, and one provision for every type that provides `SortDomain` | loads; 2 at `Circle`, 1 at `Colour` |
| w4: the typeclass, provided by `Shape` at itself through an operation of its own | loads; 2 for a circle typed `Shape` |
| w5: w4, where the operation of `Shape` with no body is itself the member | loads; the call gives no value |
| w3: the typeclass with the result type `SortDomain[T]`, at a type parameter with the requirement | loads; 2 at `Circle`, and 2 from the same operation with `requires SortDomain[S]` |
| w1: that typeclass, and `Shape` writes `requires SortDomainCarrier[Self]` | refused at load: nothing provides `SortDomainCarrier[Shape]` |
| w2: w1 with no requirement in `Shape`, called at `Shape` | refused at load: `Shape` provides no `SortDomainCarrier` |
| c4: an operation with a parameter `d: SortDomain` gets what `sortDomain()` returned | loads; 2 at `Colour`, 1 at `Tri` |
| c1: a rule runs `check` by a dot on what `sortDomain()` returned | refused at load |
| c2: a rule with a variable typed `SortDomain[Colour]` | refused at load |
| k1: a sort with a dictionary requires `SortDomain[T]` | loads; 2 at `Colour`, 1 at `Tri` |
| a1: the form with a type parameter, one provider, and `f(SortDomainCarrier[Colour].sortDomain())` over `operation f(d: SortDomain[Colour]) -> Int64 = 1` | loads; gives 1 |
| f1: that form, and a sort with a dictionary requires it | loads; 2 at `Colour`, 1 at `Tri` |
| f2: f1, where one provider of that sort does not provide the carrier | refused at load |
| g1: that form at an interface sort | refused at load |

Before the ticket WI-20261228-0SEQ1 an operation could not return a `SortDomain`, and the
program a1 was refused.

## 5. Not in this design

- **A rule that uses a returned `SortDomain` itself.** Kernel-language §5.3 says: "Not yet: a
  spec as the type of a rule's variable." It is a question of the language.
- **A shorter way to write the test of a value by a returned `SortDomain`.** Today a program
  writes a sort with a type parameter, a rule in that sort, and two operations (2.5).
- **A name, in an interface sort, for the sort that provides it.** It is a question of the
  language.

Today's build, not ticketed: the interface sort is two lines shorter in the program w5, where
the operation of `Shape` with no body is itself the member of the provision. That program
loads, and its call gives no value. Why is not looked into.

## 6. The text that changed

Proposal 077.1 §10, the entry of the sort (approved 2026-12-28). It said: "With it, a rule could
test an untyped value for a variable of an interface type." The sort does not give that
(section 1). The entry now says what the operation gets and returns, what the sort is for, that
it gives no test of an untyped value at an interface type, and that a program can write the
sort itself.

## 7. Not decided yet

The name of the sort that holds the one provision. `ByDomain` (2.2) is a name for this file
only. A name is chosen if the library gets the sort.
