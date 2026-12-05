# 079: A requirement's binder means one thing everywhere, and `requires` is its one keyword

## Status: Draft (2026-12-04), decided with the user while drafting 078. Nothing is built. Decided: `X: Spec[…]` is a binder wherever it is written; after `:-`, in any rule, a spec is a goal over the provisions and needs no keyword; the keyword, where written, is `requires` — operations keep it beside `ensures`, sorts keep it, and a rule's `require` is renamed to it; a rule may name a requirement with or without the keyword; after `:-` the keyword is optional and accepted everywhere — a rule's body and a provision's condition (the user, 2026-12-04; 078's default rows, listed here first, were withdrawn with that proposal's `default` block the same day). Reviewed the same day and revised on the review, accepted by the user: a clause's first `name:` is its label, and the named goal is refused in a head (§3); the keyword's reach in a rule, one goal, said beside an operation's list (§3); what the keyword says at a concrete type (§3); the refusal a capitalized binder meets where its name is in scope (§4); §5's count of what writes `require`, measured; a condition at a spec unrelated to its slot's admitted (§2); a named goal at a concrete type local to its body, and naming the provider the unnamed call there uses (§3, the user, the same day); a named goal at a variable refused, a rule's types being known at load (§3, 060.1 §9; the user, the same day). Nothing is left open.

## Tracked by: WI-20261204-VFREY, tagged `proposal-079`.

## Amends: [058](058-modular-instances.md) §4 (the binder's example), [060.1](060.1-written-rule-requirements.md) (a rule's `require` keyword; and §8.6, where `require up: WeakOrd[A]` was preferred by the user over the bare `up: WeakOrd[A]` — that preference is withdrawn here, both being written), kernel-language §5.3 (*A rule declares a requirement as an operation does*) and the paragraph *A condition on a named slot's provider* (WI-20261130-C77F3).

## 1. The problem

**One declaration, two keywords.** An operation and a sort write `requires Spec[…]`; a rule writes `require Spec[…]` (060.1). The singular is a leftover: 060 introduced `require[X]` to tell a guard that binds a dictionary from WI-300's check-only `requires(X)`, and 060.1 removed both forms, keeping `require` only as an optional spelling of the guard. Nothing in what they mean distinguishes the two words any more. What the singular still marked is reach — a rule's keyword stands before one goal, an operation's before a list — and §3 says that of `requires` in a sentence.

**The named form in a rule needs the keyword only because of the grammar.** MEASURED on bcc9b01c5: the bare guard works in a rule — `rule cmpT[X](?a: X, ?b: X, ?c) :- Ord[T = X], Ord.compare(?a, ?b, ?c)` cited as `cmpT(1, 5, ?c)` gives `-1`, the positional `Ord[X]` the same, and `rule cmpC(?c) :- Ord[T = Int64], Ord.compare(1, 5, ?c)` gives `-1` — while `:- Up: WeakOrd[T = X], Up.compare(…)` is a syntax error ("near `: WeakOrd`") and `:- require Up: WeakOrd[T = X], …` gives `-1`.

**`X: Spec[…]` read as two things.** The shape declares a binder in a sort's `requires` (`requires O: WeakOrd[T]`), an operation's (`requires plus: Monoid[T]`, 058 §4) and a rule's (`require up: WeakOrd[T = A]`); in a provision's condition (`provides Set[T = T] :- O: Ord[T]`, C77F3) it was described as referring to an existing slot. One spelling, two readings.

**A binder named like an operation.** 058's example names two monoids `plus` and `times`; read with the rest of the language, `plus` looks like an operation or a value, where it is a type parameter whose value is a provider — the kind of thing `SortedSet`'s `O` is.

## 2. One reading

**After `:-`, a spec is a goal over the provisions** — in a value rule as in a provision's condition (kernel-language §5.3: "A sort's type application written as a goal or a query is a type check … by the search a guard reads"). Provisions are stored as clauses of the provision relations; a spec goal is asked of them. What its parameters are decides where its answer comes from:
- **at a parameter of the clause's owner** — a rule's introducer parameter (`rule cmp[A](…) :- WeakOrd[T = A]`), a provider's own slot (`SortedSet`'s `O`) — the answer is supplied from outside, by the citation or the dispatch: a requirement;
- **at a concrete type or a variable** — `:- WeakOrd[T = Int64]` — the answer is searched for there: a type check.

**`X: Spec[…]` is a binder, and names the answer.** In a declaration it declares `X`, a type parameter of the declaration's owner: a sort's (`requires O: WeakOrd[T]`, part of the value's type), an operation's (`requires Plus: Monoid[T]`, chosen per call), a rule's (`Up: WeakOrd[T = A]`, chosen per citation; in a rule with no type parameter, the provider the search finds). In a provision's condition `X` is the providing sort's own binder — the same type parameter — and the condition adds a requirement on it for that provision: `provides Set[T = T] :- O: Ord[T]` asks that `O`, a `WeakOrd` for every `SortedSet`, be also an `Ord` where a `SortedSet` is a `Set`. Nothing in this changes what C77F3's condition does; it changes how the spec explains it. A condition naming a binder its sort does not declare is refused, as today: a provision has no bracket for a caller to fill one.

**A condition's spec need not refine its slot's** (the review of 2026-12-04, accepted by the user). `provides Set[T = T] :- O: Ord[T]` over `requires O: WeakOrd[T]` adds a refinement; `:- O: Hash[T]` asks that the provider at `O` also provide `Hash[T]`, a spec unrelated to `WeakOrd`. It is admitted: the condition is a goal asked of the provider at `O`, and a refusal would make a provision's condition the one place a spec goal is restricted by another spec, for no check it makes sound.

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

**A clause's first `name:` is its label.** `rule`, `constraint` and a proof's step each take an optional `label:` before the clause. A rule may also be written body first, the body before `-:` and the head after it: `rule WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c) -: cmp(?a, ?b, ?c)` is `rule cmp(?a, ?b, ?c) :- WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)`. In that form the body's first goal stands where a label would. MEASURED on 1ca38bb68: `rule lbl: WeakOrd[T = Int64], WeakOrd.compare(1, 5, ?c) -: bodyFirst(?c)` loads and `bodyFirst(?c)` gives `-1`, `lbl` its label and the guard unnamed.

With the named goal admitted, the same text could be read a second way — `lbl` a name for the requirement — and the two readings mean different things. It keeps the one it has: the `name:` that follows `rule` or `constraint` is the label, always. So in

```anthill
rule Up: WeakOrd[T = A], Up.compare(?a, ?b, ?c) -: cmp(?a, ?b, ?c)
```

`Up` is the rule's label, the requirement is unnamed, and `Up.compare` has no requirement to call through: the clause is refused, as it is today (MEASURED on 1ca38bb68, "rule-body goal `Up.compare` names nothing"). An author who means the named requirement there writes it so that the first `name:` is not it, in any of three ways, none of them a form of its own:

```anthill
rule cmp(?a, ?b, ?c) :- Up: WeakOrd[T = A], Up.compare(?a, ?b, ?c)             -- head first
rule requires Up: WeakOrd[T = A], Up.compare(?a, ?b, ?c) -: cmp(?a, ?b, ?c)    -- the keyword
rule byUp: Up: WeakOrd[T = A], Up.compare(?a, ?b, ?c) -: cmp(?a, ?b, ?c)       -- a label before it
```

In the second, `requires` is not in the head: it opens the body's first goal, which in a body-first clause is what follows `rule`. A keyword cannot be a label, so what follows it is the named goal. In the third, `byUp` is the label and `Up` the requirement's name.

Heads and bodies share one goal production, so the named goal also parses in a head (after `-:`, or before `:-`); it is refused there, as `let`, `!` and the keyword form are — a head declares no requirement.

**In a rule the keyword stands before one goal.** An operation's `requires` opens a list, every item of it a requirement or a precondition; after `:-` it prefixes the goal it is written before and no other — in `:- requires WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)` the call is an ordinary goal. Nothing depends on the difference, the bare goal meaning what the keyworded one does.

**After `:-` the keyword is optional, and accepted everywhere** (the user, 2026-12-04): in a rule's body as above, and in a provision's condition — `provides Set[T = T] :- requires O: Ord[T]` is `provides Set[T = T] :- O: Ord[T]`. Where it is written it says the goal is a spec goal, read as §2 reads it; it changes nothing the bare goal means. At a concrete type that is a type check — `requires WeakOrd[T = Int64]` is `WeakOrd[T = Int64]` — and the keyword does not turn it into something a citation supplies.

**A named goal at a concrete type is local to its body** (the user, 2026-12-04). `rule c(?c) :- Up: WeakOrd[T = Int64], Up.compare(1, 5, ?c)` has no type parameter and declares nothing a citation fills: `Up` names the provider the search finds, and `c[Up = Descending](?c)` is refused. A rule whose caller is to choose the provider declares the parameter, `rule c[A](…) :- Up: WeakOrd[T = A], …`.

**One name, and the unnamed call reads it; two, and it is refused** (the user, 2026-12-04; unchanged from 058 §3.3 and 060.1 §8.5). A name is the key a citation or a type binds, and inside the body it tells two requirements of one spec apart. With one requirement there is nothing to tell apart, so the call need not write it — `SortedSet` declares `requires O: WeakOrd[T]` and its bodies call `WeakOrd.compare(x, y)`:

| requirements of one spec at one type | `WeakOrd.compare(…)` | `Up.compare(…)` |
|---|---|---|
| one, unnamed | reads it | not writable |
| one, named `Up` | reads it | reads it |
| two, named `Up` and `Down` | refused, naming both | each reads its own |

At a concrete type the same holds with no rule of its own: `Up: WeakOrd[T = Int64]` names the provider a call of `WeakOrd` at `Int64` uses — chosen as that call's is, and refused where that call is — so `Up.compare(1, 5, ?c)` and `WeakOrd.compare(1, 5, ?c)` in one body never differ.

**A named goal at a variable is refused** (the user, 2026-12-04). `Up: WeakOrd[T = ?t]` with `?t` a variable would name a different provider at each answer, and `Up.compare(…)` would call through one chosen at run time. A rule's types are known at load, as an operation's are (060.1 §9), and so is the provider a name stands for: the named goal is written at a type parameter or at a concrete type, and at a variable it is refused, saying so. The unnamed `WeakOrd[T = ?t]` stays the type check it is. `require` is no keyword: written, it is refused, naming `requires`. WI-300's `requires(X)` stays refused (060.1).

kernel-language §5.3, the guard sentence, becomes (approved by the user 2026-12-04): *The guard may be written bare, `WeakOrd[T = A]`, or with the keyword `requires`, as an operation's and a sort's requirements are, `requires WeakOrd[T = A]`; and under a name, `Up: WeakOrd[T = A]` or `requires Up: WeakOrd[T = A]`, which the body calls through, `Up.compare(?a, ?b, ?c)`, and a citation's bracket binds, `cmp[Up = Descending](1, 5, ?c)` (§5.4). In a rule with no type parameter the name names the provider the search finds. `require` is not a keyword: written, it is refused, naming `requires`.*

## 4. A binder is written as a type parameter

A binder is capitalized, as the type parameter it is: `O`, `Plus`, `Up`. A convention, not a check — the spec's own `Semi` example already writes `requires Plus: Mon[T]` (WI-20261013-50ZMN). 058 §4's `biFold` and 060.1's examples are rewritten to it (`requires Plus: Monoid[T], Times: Monoid[T]`, `Plus.combine(…)`), and so are kernel-language's own lowercase binders (`requires m: Mon[T = HT]`, `plus: Monoid[T]`, `lo: Ord[T]`, `ok: WeakOrd[T = K], ov: WeakOrd[T = V]`), their text agreed with the user as the §5.3 sentence was.

A capitalized binder is written where sorts are named, and a binder that names something in scope is refused. MEASURED on 1ca38bb68: `require Up: WeakOrd[T = X]` in a namespace that declares `sort Up` — or labels a rule `Up` — is refused, "the requirement name `Up` … also names something in scope, so `Up.…` in the body would have two readings; rename the requirement". The refusal stays; `Plus` and `Times` will meet it more often than `plus` and `times` did, and the answer is the one it gives, another name.

## 5. The work

One stage:
- grammar — the rule-body keyword `requires` for `require`, the named goal `X: Spec[…]` among a rule body's goals, and an optional `requires` before each of a provision's conditions, checked for conflicts (a named argument `field: value` stands only inside parentheses; a clause's label, §3 — the first `name:` after `rule`, `constraint` or a proof step's `rule` stays the label, and the named goal is refused in a head): tree-sitter and its corpus, rustland's converter, scaland's parser;
- the refusal of `require`, naming `requires`; and the refusals that name `require` as the form to write, reworded — MEASURED on 1ca38bb68, `requires(WeakOrd[T = Int64])` in a rule body is refused with "or with the keyword, `require Spec[T = A]`; to call through it by name, `require s: Spec[T = A]`", and a second diagnostic's text (`load.rs`, "`:- require Spec[T = A], …`, and type a column at it") writes it too;
- kernel-language §5.3's sentence as above, and the C77F3 paragraph restated as a binder on the sort's own slot;
- what writes `require`, rewritten — MEASURED on 1ca38bb68: 16 test files of `rustland/anthill-core/tests/include`, about 80 goals (`wi_j9ssg_rule_citation_bracket_test.rs` 17, `wi_qmfc5_typed_head_anchor_test.rs` 16, `wi_96ztm_two_dictionaries_test.rs` 10), and the corpus file `require_goal.txt`; no `.anthill` file of the standard library or the examples does; and 058 §4's, 060.1's and kernel-language's examples (§4).

Rows: the four forms above load and answer alike — `cmp(1, 5, ?c)` gives `-1`, `cmp[Up = Descending](1, 5, ?c)` gives `1` over a `Descending` witness; a citation's bracket naming the binder of a rule with no type parameter (`c[Up = Descending](?c)`) is refused; an unnamed call beside one named requirement answers as the named call does, at a type parameter and at a concrete type, and beside two named ones is refused naming both; a named goal at a variable (`Up: WeakOrd[T = ?t]`) is refused, the unnamed one there unchanged; a named binder in a rule with no type parameter names the provider found (`rule c(?c) :- Up: WeakOrd[T = Int64], Up.compare(1, 5, ?c)` gives `-1`); `require …` and `requires(X)` are refused, each naming the spelling to write; the bare `:- Ord[X]` unchanged; C77F3's rows unchanged, and the same rows with `requires` written before the condition (`provides Set[T = T] :- requires O: Ord[T]`) answer alike; a labelled body-first clause keeps its label (`rule lbl: WeakOrd[T = Int64], WeakOrd.compare(1, 5, ?c) -: bodyFirst(?c)` gives `-1` as today, and `Up.compare` in that body with `Up` its label is refused), and the same clause with `requires Up: …` first calls through `Up`; a named goal in a head is refused; a condition at a spec unrelated to its slot's (`:- O: Hash[T]`) holds where the provider at `O` provides it and not elsewhere; a binder naming a sort in scope refused as today.

## 6. Open

Nothing. The first draft's question, a condition's binder at a spec unrelated to its slot's, is answered in §2 (admitted); the review's three on a named goal outside a type parameter are answered in §3.
