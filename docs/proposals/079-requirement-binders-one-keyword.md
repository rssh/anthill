# 079: A requirement's binder means one thing everywhere, and `requires` is its one keyword

## Status: Draft (2026-12-04), decided with the user while drafting 078. Nothing is built. Decided: `X: Spec[…]` is a binder wherever it is written; after `:-`, in any rule, a spec is a goal over the provisions and needs no keyword; the keyword, where written, is `requires` — operations keep it beside `ensures`, sorts keep it, and a rule's `require` is renamed to it; a rule may name a requirement with or without the keyword; after `:-` the keyword is optional and accepted everywhere — a rule's body and a provision's condition (the user, 2026-12-04; 078's default rows, listed here first, were withdrawn with that proposal's `default` block the same day).

## Tracked by: WI-20261204-VFREY, tagged `proposal-079`.

## Amends: [058](058-modular-instances.md) §4 (the binder's example), [060.1](060.1-written-rule-requirements.md) (a rule's `require` keyword), kernel-language §5.3 (*A rule declares a requirement as an operation does*) and the paragraph *A condition on a named slot's provider* (WI-20261130-C77F3).

## 1. The problem

**One declaration, two keywords.** An operation and a sort write `requires Spec[…]`; a rule writes `require Spec[…]` (060.1). The singular is a leftover: 060 introduced `require[X]` to tell a guard that binds a dictionary from WI-300's check-only `requires(X)`, and 060.1 removed both forms, keeping `require` only as an optional spelling of the guard. Nothing distinguishes the two words any more.

**The named form in a rule needs the keyword only because of the grammar.** MEASURED on bcc9b01c5: the bare guard works in a rule — `rule cmpT[X](?a: X, ?b: X, ?c) :- Ord[T = X], Ord.compare(?a, ?b, ?c)` cited as `cmpT(1, 5, ?c)` gives `-1`, the positional `Ord[X]` the same, and `rule cmpC(?c) :- Ord[T = Int64], Ord.compare(1, 5, ?c)` gives `-1` — while `:- Up: WeakOrd[T = X], Up.compare(…)` is a syntax error ("near `: WeakOrd`") and `:- require Up: WeakOrd[T = X], …` gives `-1`.

**`X: Spec[…]` read as two things.** The shape declares a binder in a sort's `requires` (`requires O: WeakOrd[T]`), an operation's (`requires plus: Monoid[T]`, 058 §4) and a rule's (`require up: WeakOrd[T = A]`); in a provision's condition (`provides Set[T = T] :- O: Ord[T]`, C77F3) it was described as referring to an existing slot. One spelling, two readings.

**A binder named like an operation.** 058's example names two monoids `plus` and `times`; read with the rest of the language, `plus` looks like an operation or a value, where it is a type parameter whose value is a provider — the kind of thing `SortedSet`'s `O` is.

## 2. One reading

**After `:-`, a spec is a goal over the provisions** — in a value rule as in a provision's condition (kernel-language §5.3: "A sort's type application written as a goal or a query is a type check … by the search a guard reads"). Provisions are stored as clauses of the provision relations; a spec goal is asked of them. What its parameters are decides where its answer comes from:
- **at a parameter of the clause's owner** — a rule's introducer parameter (`rule cmp[A](…) :- WeakOrd[T = A]`), a provider's own slot (`SortedSet`'s `O`) — the answer is supplied from outside, by the citation or the dispatch: a requirement;
- **at a concrete type or a variable** — `:- WeakOrd[T = Int64]` — the answer is searched for there: a type check.

**`X: Spec[…]` is a binder, and names the answer.** In a declaration it declares `X`, a type parameter of the declaration's owner: a sort's (`requires O: WeakOrd[T]`, part of the value's type), an operation's (`requires Plus: Monoid[T]`, chosen per call), a rule's (`Up: WeakOrd[T = A]`, chosen per citation; in a rule with no type parameter, the provider the search finds). In a provision's condition `X` is the providing sort's own binder — the same type parameter — and the condition adds a requirement on it for that provision: `provides Set[T = T] :- O: Ord[T]` asks that `O`, a `WeakOrd` for every `SortedSet`, be also an `Ord` where a `SortedSet` is a `Set`. Nothing in this changes what C77F3's condition does; it changes how the spec explains it. A condition naming a binder its sort does not declare is refused, as today: a provision has no bracket for a caller to fill one.

## 3. One keyword

`requires` is the keyword wherever a requirement is written with one:
- **operations** — unchanged, the precondition half of `requires` / `ensures`, holding spec requirements and value preconditions in one list (`requires neq(b, 0), Lo: Ord[T = Int64]`);
- **sorts** — unchanged;
- **rules** — `requires` replaces `require`, and stays optional. A rule's requirement is written in any of four ways, all one requirement:

```anthill
rule cmp[A](?a: A, ?b: A, ?c) :- WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)
rule cmp[A](?a: A, ?b: A, ?c) :- requires WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)
rule cmp[A](?a: A, ?b: A, ?c) :- Up: WeakOrd[T = A], Up.compare(?a, ?b, ?c)
rule cmp[A](?a: A, ?b: A, ?c) :- requires Up: WeakOrd[T = A], Up.compare(?a, ?b, ?c)
```

The third is new: the named goal, the shape provision conditions already accept (`slot_condition`), admitted among a rule body's goals.

**After `:-` the keyword is optional, and accepted everywhere** (the user, 2026-12-04): in a rule's body as above, and in a provision's condition — `provides Set[T = T] :- requires O: Ord[T]` is `provides Set[T = T] :- O: Ord[T]`. Where it is written it says the goal is a requirement; it changes nothing the bare goal means. `require` is no keyword: written, it is refused, naming `requires`. WI-300's `requires(X)` stays refused (060.1).

kernel-language §5.3, the guard sentence, becomes (approved by the user 2026-12-04): *The guard may be written bare, `WeakOrd[T = A]`, or with the keyword `requires`, as an operation's and a sort's requirements are, `requires WeakOrd[T = A]`; and under a name, `Up: WeakOrd[T = A]` or `requires Up: WeakOrd[T = A]`, which the body calls through, `Up.compare(?a, ?b, ?c)`, and a citation's bracket binds, `cmp[Up = Descending](1, 5, ?c)` (§5.4). In a rule with no type parameter the name names the provider the search finds. `require` is not a keyword: written, it is refused, naming `requires`.*

## 4. A binder is written as a type parameter

A binder is capitalized, as the type parameter it is: `O`, `Plus`, `Up`. A convention, not a check — the spec's own `Semi` example already writes `requires Plus: Mon[T]` (WI-20261013-50ZMN). 058 §4's `biFold` and 060.1's examples are rewritten to it (`requires Plus: Monoid[T], Times: Monoid[T]`, `Plus.combine(…)`).

## 5. The work

One stage:
- grammar — the rule-body keyword `requires` for `require`, the named goal `X: Spec[…]` among a rule body's goals, and an optional `requires` before each of a provision's conditions, checked for conflicts (a named argument `field: value` stands only inside parentheses): tree-sitter and its corpus, rustland's converter, scaland's parser;
- the refusal of `require`, naming `requires`;
- kernel-language §5.3's sentence as above, and the C77F3 paragraph restated as a binder on the sort's own slot;
- the two test files that write `require`, and 058 §4's and 060.1's examples, rewritten.

Rows: the four forms above load and answer alike — `cmp(1, 5, ?c)` gives `-1`, `cmp[Up = Descending](1, 5, ?c)` gives `1` over a `Descending` witness; a named binder in a rule with no type parameter names the provider found (`rule c(?c) :- Up: WeakOrd[T = Int64], Up.compare(1, 5, ?c)` gives `-1`); `require …` and `requires(X)` are refused, each naming the spelling to write; the bare `:- Ord[X]` unchanged; C77F3's rows unchanged, and the same rows with `requires` written before the condition (`provides Set[T = T] :- requires O: Ord[T]`) answer alike.

## 6. Open

1. **A condition's binder that does not strengthen the sort's.** `provides Set[T = T] :- O: Ord[T]` over `requires O: WeakOrd[T]` adds a refinement. A condition naming the slot at an unrelated spec (`:- O: Hash[T]`) asks that the provider at `O` also provide `Hash[T]` — meaningful, and odd. Refuse a condition whose spec neither is nor refines the slot's, or admit it?
