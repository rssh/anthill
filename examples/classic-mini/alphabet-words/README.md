# Words over an alphabet

Every three-letter word over `{a, b, c}` — 27 of them — and the 12 with no
letter next to itself. Generate-and-test, like `map-colouring`, with one
difference that is the whole point: the domain is a **recursive type**.

## The problem

A word is a list of letters. "Every word of length three" is a search over
`List[Letter]`, and `x != y` between neighbours is the test.

## The encoding

**A letter is a sort.** `sort Letter { entity a, entity b, entity c }`.

**The domain is a sort's `fill`.** A sort with constructors has a
`SortDomainFill` provision, and its `fill` is the domain. It is not written here:
the loader DERIVES it, one clause per constructor, the constructor in the head
and each field's own domain filled in the body (WI-743, WI-20260925-SHED7;
kernel-language §5.3). What it derives for the two sorts this example uses is
exactly:

```anthill
provides SortDomainFill[Letter] where
  rule fill(a) :- true
  rule fill(b) :- true
  rule fill(c) :- true
end

provides SortDomainFill[List[T]] :- SortDomainFill[T] where
  rule fill(nil) :- true
  rule fill(cons(?h, ?t)) :- SortDomainFill[List[T]].fill(?t), SortDomainFill[T].fill(?h)
end
```

That is the inductive definition of a type's inhabitants, read as a generator.
Three things about it carry the example:

- **The element's domain travels as a dictionary.** The `List` provision's
  condition, `SortDomainFill[T]`, is the element's domain. A caller at
  `List[T = Letter]` hands it `Letter`'s, and the `cons` clause fills the head
  through it. The same clauses serve `tiny-sat`'s `List[T = Bit]`.
- **Clause order is enumeration order.** Base constructors first, and in the
  `cons` branch the tail before the head, so a completely free word comes out
  by length: `nil`, `[a]`, `[b]`, `[c]`, `[a, a]`, … — fair, and infinite. The
  derivation writes those two orderings deliberately; they are what "fair"
  means here, not a side effect of how the clause happens to be laid out.
  Finiteness is NOT a condition on a sort having a domain — it only decides
  whether the stream ends.
- **Mode does the rest.** Bound, `fill` checks membership: the value's
  constructor selects the one clause it heads. Partly bound — a spine with free
  cells — it fills the cells. Unbound, it enumerates. `check`, the rule of
  `SortDomain`, tests and never generates: it waits on a free cell.

**The rule binds the spine first.**

```anthill
rule word(w: List[T = Letter]) :- w <=> [?, ?, ?]
```

`w: List[T = Letter]` is a typed head parameter, and that annotation is the
whole generator. The `<=>` fixes three cells and the domain goal the annotation
generates fills them: 27 rows, then the search ends.

**The generated goal goes AFTER the written body**, and this example is where
that was measured. Put the domain goal *first* and the program never ends: it
enumerates every word of every length and the `<=>` prunes each one, so after
the 27 matches it keeps producing longer words that never match. That is why a
derived domain goal is appended while WI-742's conformance guard is prepended —
the two placements are not interchangeable, and neither is a style choice.

## What this example used to work around

Until WI-743 the domain was written out by hand, in this file, as a relation
`domain(?x, T)` in the shape the loader then derived — and the rule carried an
explicit `domain(?w, List[T = Letter])` goal instead of a typed head. The annotation
loaded, but it only CHECKED a value's carried type (WI-742) and returned one
*conditional* answer with nothing generating. This example was the driver for
the change: the hand-written relation was deleted, and the counts held.

## Running

```bash
cd rustland && cargo build -p anthill-cli
./rustland/target/debug/anthill run examples/classic-mini/alphabet-words/
```

Prints `27` then `12`. To see the enumeration order of the unbounded domain,
query `any_word` — the domain with nothing binding the spine — under a cap:

```bash
./rustland/target/debug/anthill query -p examples/classic-mini/alphabet-words \
  --max-results 8 'classic.alphabet.any_word(?w)'
#   ?w = nil
#   ?w = [a]
#   ?w = [b]
#   ?w = [c]
#   ?w = [a, a]
#   ...
```

Parameterized types also work directly in a query's type bracket. For example,
test membership of the empty word with:

```bash
./rustland/target/debug/anthill query -p examples/classic-mini/alphabet-words \
  -i 'classic.alphabet.*' -i 'anthill.prelude.List' \
  -i 'anthill.prelude.List.*' -i 'anthill.reflect.SortDomain' \
  'SortDomain[T = List[T = Letter]].check(nil())'
#   true
# 1 solution(s)
```

Import `List` itself as well as its members: `List.*` alone does not put the
sort name in scope. A missing name in a type bracket is reported as an error
(WI-20260911-7FP1M). Use `any_word` above for enumeration; `check` tests
membership. The kernel's own type test, `anthill.kernel.domain`, is not written
in a program or a query: it is refused, naming this `check` (077 S3b).
