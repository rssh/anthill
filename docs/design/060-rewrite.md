# 060 rewritten — what a type in a clause compiles to (design, 2026-12-20)

**Status.** Discussion with the user, 2026-12-20, while working WI-20261127-V69PS (077 S3b; step
6c is on hold behind it). Nothing is built. Proposal 060 is not edited yet. The new text of 060 is
drafted whole in [`060-draft.md`](060-draft.md) (the user, 2026-12-20: "maybe generate new version
of 060 and will work on top of it?"); it holds what is decided, and this file stays as the history:
the decisions in the user's words, the measured programs, the alternatives. §1 here drafted the
text that replaces 060's outdated parts, passage by passage. The programs are in
`docs/measurements/060-rewrite/`: `run.sh <anthill CLI>`, and `today.txt`, their answers on the
debug CLI built 2026-12-20 from d8c265847 with step 6c.1's uncommitted change.

**Why.** The user, 2026-12-20:

- "full traverse is 'invisible', I think if we have full traverse which are on boundary, than we
  should make operation explicit."
- "I think 077 can't list *every type*. it should be general, and describe the approach for any
  code, not for set of known sorts"
- "untyped column with no written check -- should be refused at load."
- "Actually - you aks a questions without specifying a design", "Let at first redesign,", "At
  first - let rewrite outdated part", "Then - what things become problematic"
- "in general - we can look on untyped rules in typed context by any ways. As on rules with
  type-parameters (then they should pass SortDomain[U]) for each type parameters, or as rules
  without information about incoming variable."

## 1. 060's outdated parts, rewritten to what is built

060 was written in August and September 2026. Since then, four things have changed. Each was
decided with the user, and 060 says none of them.

1. Nothing reads a type off a value (060.1 §9 item 5, 073 §6.2).
2. A typed column's test is its type's `SortDomain` `check`, which walks the value (077 §9).
   A call whose argument the caller has proven runs no test (WI-20261124-YFD7F).
3. `Fillable` is removed (2026-12-19).
4. A column with no written type gets a test, chosen by the kind of type it is given (077 S3b
   step 5, kernel-language §5.3 and §8.1). 060 has no such case.

Below, each outdated passage of 060 is shown as it is now, word for word, then as new text, then
why. A table row is shown in its table. The new text follows the decisions of §2.1, so §1.2 is the
typed head as decided (decision 7), not as built today.

### 1.1 The rule (060, "The rule")

**060 now:**

> **A type-level declaration written in a rule clause compiles, at typing time, into a
> generated goal in the clause body. At run time the generated goal only reads the
> CARRIED TYPE of a value (`value_type_term`, WI-578) and the `provides`/sort-ops
> tables built at load. It performs no typing operations — no inference, no type
> unification, no instance selection.**
>
> All selection happens in the typing pass; run time reads the value's carried type
> — a stored term, nothing is computed or collapsed — and selects from the
> load-built tables with it (the head constructor picks the entry, the type
> arguments flow to the sub-dictionary fetches). Even a typed head's conformance test
> is such a read: sort relations are facts, so conformance at a ground carried
> type is lookup over stored relations, not derivation.
>
> Replaced in part by 073 §6.2 (2026-11-09): a requirement no caller passes is refused at
> load, not fetched from the carried type.

**New:**

> **A type-level declaration written in a rule clause compiles, at typing time, into generated
> goals in the clause body. At run time those goals run the clauses of dictionaries the typing pass
> chose. They perform no typing operations — no inference, no type unification, no provider
> selection — and nothing reads a type off a value.**
>
> All selection happens in the typing pass. A requirement's dictionary is passed by the caller, and
> a requirement no caller passes is refused at load (073 §6.2). A value is checked against a type
> the typing fixed (060.1 §9 item 5): a typed head's tests and its generator are its type's
> `SortDomain` members, `check` and `fill` (§2.3, 077 §9).

**Why:** 060.1 §9 item 5, "Nothing reads a type off a value"; 073 §6.2; 077 §9.

### 1.2 A typed head column (060's table; §2, first paragraph; §2's mode table)

**060 now** (the table under "The rule"):

| written | generated body goal | does |
|---|---|---|
| `requires(X)` — delivered (WI-300) | `find_dictionary(…)`, check-only | **guard**: the clause fires only where X resolves |
| `require[X]` — WI-1040 | `find_dictionary(…, out: ?d)` | guard + **bind**: X's dictionary is in clause scope; covered calls dispatch through it |
| `?x: T` on a relational head — WI-742 | a type test before the body, `SortDomain[T].fill(?x)` after it (§2.3) | guard + **column type** (052's declared column, true by construction) + **generator** where `T` has values to list (§2.2) |

**New** (060's first two rows are one row, in today's form; a fourth column, the clause each one becomes; the third column in plain words; the typed head as decided, §2.1 decision 7):

| written | generated body goals | what they do | the clause it becomes |
|---|---|---|---|
| a requirement at the rule's type parameter, kernel-language §5.3 and proposal 079: `rule cmp[A](?a: A, ?b: A, ?c) :- requires WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)`; the keyword may be left out, `WeakOrd[T = A]`; named, `requires Up: WeakOrd[T = A]` | a read of the dictionary the citation passes, `find_dictionary(…, out: ?d)` | **declare**: each citation passes a provider of `WeakOrd` at the type it fixes for `A`; the load finds it, or refuses the citation. **bind**: the calls of `WeakOrd`'s operations go through it | `rule cmp(?a, ?b, ?c) :- find_dictionary(…, out: ?d), WeakOrd.compare(?a, ?b, ?c)`, with `compare` going through `?d` |
| `?x: T` on a relational head, WI-742: `rule p(?x: T) :- body` | `SortDomain[T].fill(?x)` after the body (§2) | **list**: where nothing gave `?x` a value, the fill gives it each value of `T`'s domain, one answer each (§2.2). **test**: where `?x` has a value, the fill tests it. **declare**: the typing reads `p`'s column as a `T` (052); the fill, and the caller's proof where no fill runs, make that true of every answer | `rule p(?x) :- body, SortDomain[T].fill(?x)` |

060's first two rows name forms that are load errors today (kernel-language §5.3:
"`require[X]`, `?d = require[X]` and `requires(X)` are not rule-body goals"). No `.anthill` file of
the stdlib, the examples or anthill-todo writes either; 39 test files mention `require[`. Today a
rule writes a requirement as a goal naming the spec at its type parameter, with the keyword or
without it (`require` today, `requires` under proposal 079), and the clause reads the dictionary the
citation passes. So the two rows are one, written as 079 decides. The user, 2026-12-20: "Is require[X} used, maybe remove it?", "So, in new we can remove
thir table rows?", "but requires X. form. (and just X). is not listen in the table, Why ?".

**060 now** (§2, first paragraph):

> The WI-582 restriction (`?x: T` only on `@[simp]`/`@[unfold]` heads) is enforcement
> coverage, not semantics. Lifted by this rule: on a relational head the annotation
> compiles to a type test prepended to the body and the fill of `T`'s `SortDomain`
> appended after it (§2.3) — the head itself stays structurally bare, so the
> discrimination tree indexes it identically. The fill is called by name for a sort
> with no parameters, through the dictionary a ground type builds for a parameterised
> one, and through a requirement read — which a citation fills — for a type variable.

**New** (the paragraph, and a new block after §2's mode table):

> WI-582 allowed `?x: T` in a rule head on a rewrite rule only (`@[simp]`, `@[unfold]`). On a
> relational head it was refused, because nothing tested the type there yet. This rule lifts that
> limit: on a relational head the annotation compiles to `T`'s `SortDomain` `fill`, appended after
> the body (§2.3). The
> head itself stays structurally bare, so the discrimination tree indexes it identically. The fill is called by name for a sort with no
> parameters, through the dictionary a ground type builds for a parameterised one, and through a
> requirement read — which a citation fills — for a type variable.
>
> **What a call runs.** The callee runs its body, then its fill. The words are defined in
> `docs/terms.md`.
>
> - Where `?x` has no value, the fill gives it each value of `T`'s domain, one answer each. With
>   `rule colour(?x: Colour) :- true`, `colour(?x)` answers `red`, `green`, `blue`.
> - The body runs first, and may give `?x` a value. Then the fill tests it. With `rule
>   fromBody(?x: Colour) :- ?x <=> red`, `fromBody(?x)` answers `red`. With `rule fromBodyHb(?h:
>   Hue) :- ?h <=> hb`, where `Hue`'s domain leaves out `hb`, `fromBodyHb(?h)` answers nothing.
> - A value the call passes is tested the same way, after the body. Where an unbound variable is
>   in it, the fill gives that variable values. With `rule twoColours(?l: List[T = Colour]) :-
>   true`, `twoColours([red, ?c])` answers `?c` = `red`, `green`, `blue`.
>
> **The caller proves what it passes.** In a clause body, each part of a value a call passes at
> a typed column is proven at load, or is a variable no earlier goal binds, which the callee's
> fill gives values. Otherwise the load refuses the clause, and names what to write: a check
> before the call, `SortDomain[T = X].check(?x)`, or a type on the caller's column. A value is
> proven where it is:
>
> - one of the caller's own typed columns, or a part of one;
> - a value an earlier goal of the clause gives at a typed column of the same type;
> - a value an earlier goal binds and a written check tests, before the call;
> - a literal, or a construction of proven parts;
> - an effect-free call's result at its declared type.
>
> [Open: reading A or B, `../design/060-rewrite.md` §2.3, decides whether an untyped rule's
> column is a proof. A literal at a written domain: §2.4, open point b.]
>
> A call that passes a proven value runs no fill: the value is tested already
> (WI-20261124-YFD7F). Nor does a call that passes a variable of one of the caller's own typed
> columns: the caller's fill gives it values. With `rule outer(?x: Colour) :- colour(?x)`,
> `outer(?x)` answers the three colours, filled once, by `outer`.

**060 now** (§2's mode table, first row):

| `?x` at the read | outcome |
|---|---|
| bound, carried type conforms to T — and, where T's `SortDomain` has cases, the fill holds (§2.2) | hold — keep the binding |

**New:**

| `?x` at the read | outcome |
|---|---|
| bound, and `T`'s `SortDomain` `fill` holds of the value (§2.2) | hold — keep the binding |

**Why:** decision 7 (§2.1) moves the test to the caller, so the callee runs no check in front of
its body. 077's table of what changes (amended 2026-12-14) already removed the guard after S3b's
step 6e. WI-20261124-YFD7F runs no test at a proven call. 060.1 §9 removed the carried type. The table's
fourth column and its plain third column are the user's (2026-12-20: "Or add to table column with
final looks", "I can't understand 3-rt column", "what mean 'check + column type' ?"). Its first two
rows say "test" where 060 says "guard": "guard" names `__domain_guard` in the code. The paragraph
says what WI-582's limit was (the user: "What is WI-582 restriction?").

**Notes on 1.2, not part of the new text.**

- **The words.** A variable is bound or unbound; a term is ground when no unbound variable is in
  it. The user, 2026-12-20: "What means partyl bound ?!!!", "We have logical variable, it can be
  bound or not !!!". This record first wrote "complete" and "partly bound", as kernel-language
  §5.3 does ("A complete argument", "An argument with an unbound part"). In
  `twoColours([red, ?c])` the column's variable is bound, to a term that is not ground.
- **The spec says "An unbound argument runs the guard and the `fill`"** (kernel-language §5.3,
  "A typed column's tests"). An argument runs nothing: the call runs the goals. The user,
  2026-12-20: "how argument can run". Rewording §5.3 the same way is a spec change, to be shown
  to the user first.
- **The guard and the check in front are left out of the new text.** The user, 2026-12-20: "So,
  we can write in table - only SortDomain.check?", then "Let move in the caller". 077 removes the
  guard after S3b's step 6e (amended 2026-12-14), and decision 7 removes the check in front. The
  code runs both until then. The examples' answers are measured on today's build; the caller
  design keeps them (reasoned, not built). Today it runs only where the argument is unbound, and there it waits.
  It tests nothing the fill after the body does not test again, more deeply.
- **A waiting goal does not stop the body.** The user: "If guard waits on inbound typed value,
  this means that any information flow from body to head is impossible." It is possible: the
  body runs and may give the head its value. `fromBody(?x)` answers `red` (measured).
- **No mark on a variable skips the guard.** The user remembered "in substitution ? - flag, that
  logical value is typed and not call guard on already typed value". The substitution has a store
  of type marks on variables (WI-502 steps 1 and 2: WI-570 and WI-571), and the type reader
  `var_type_term` reads a mark for a variable with no value. Only the substitution's own unit
  tests write one: no other caller of `add_type_constraint` was ever added (`git log -S`). The
  guard reads none: on a variable with no value it is set aside (`builtin_type_domain`). A test
  is skipped by the caller's proof, decided at load, not by a mark on the variable.

### 1.3 A column with no written type (missing from 060; what is built)

This is kernel-language §5.3 and §8.1. A column the clause writes no type on has the type the
clause's typing gives it. What the column runs depends on the KIND of that type, in four cases.
`Hue` below has three constructors, `hr`, `hg` and `hb`, and a written domain that lists `hr` and
`hg` (`kinds.anthill`).

| the type the typing gives | the column runs | program | answers today |
|---|---|---|---|
| a data sort with a variable in it: `List[T = ?e]` | what a written type runs: the guard, the check and the fill, at the instance the call fixes (§8.1) | `rule firstOf(?l, ?x) :- ?l <=> cons(head: ?x, tail: ?)` | `firstOf([hb], ?x)`: none |
| a sort with constructors, with a domain and no variable: `Hue`, `List[T = Hue]` | the check alone (§5.3) | `rule anyHue(?h) :- palH(?h)`, over `fact palH(hr)` and `fact palH(hb)` | `hr` alone |
| any other type with no variable: `Bool`, `Int64`, a tuple | nothing (§5.3) | `rule anyPair(?p) :- palT(?p)`, over `fact palT((hr, 1))` and `fact palT((hb, 2))` | `(hr, 1)` and `(hb, 2)` |
| a type variable, or a spec | nothing (§8.1, "Not reached") | `firstOf`'s `?x` | |

So `hb` alone is refused, and `hb` in a list is refused, but `hb` in a pair is answered.

The first kind fills, so a rule with no type written anywhere generates values. Over `firstOf`,
`rule lens(?n) :- firstOf(?l, hr), List.length(?l, ?n)` answers 1, 2, 3, … up to the step limit:
the fill lists the open tail (`kinds4.anthill`). Write the element as a constant instead,
`rule firstC(?l, ?x) :- ?l <=> cons(head: ?x, tail: ?), ?x <=> hr`, and the column is of the
second kind. Then `lensC` gives one conditional answer, the check waiting on the tail. The two
rules differ by one goal.

A call that fixes nothing of such a type is refused at load. Over `rule len(?l, ?n) :-
List.length(?l, ?n)`, `rule lenAll(?n) :- len(?l, ?n)` is refused: "the type of `len`'s column
`_1` is left open at this goal: it is `List[T = ?T]`, and nothing fixes its `T`"
(`lenall.anthill`). `List.length` needs nothing of `T`; the hidden fill does.

In a typed rule over an untyped one, the walk is the untyped rule's own. Over `rule src(?l) :-
?l <=> [1, …, n]`, `rule listI(?l: List[T = Int64]) :- src(?l)` takes 7 steps an element, as
`rule listU(?l) :- src(?l)` does (`077-s3b-check-member.md`, "The walk's depth").

**Not a draft for 060.** This section records what is built, so that §3 can say what changes.
060's text for a column with no written type waits on the redesign (§2).

### 1.4 `Fillable` (060 §2.3's code and first bullet; the per-field table; two sentences)

**060 now** (§2.3's code):

```anthill
namespace anthill.reflect
  sort SortDomain
    sort T = ?
    provides Fillable[T = T]       -- proposal 067
  end
end
```

**New:**

```anthill
namespace anthill.reflect
  sort SortDomain
    sort T = ?
    rule fill(?x)     -- ?x is given a value of T: one answer per value
    rule check(?x)    -- ?x, bound, is a value of T
  end
end
```

**060 now** (§2.3, first bullet):

> - **`SortDomain provides Fillable`** (user, 2026-09-25). `Fillable` is the interface
>   ([proposal 067](067-fillable.md)): one rule, `fill(?x)`, which fills `?x` with a value of `T`.
>   `SortDomain` is the implementation the loader derives for every sort with constructors, and its
>   `fill` IS the sort's domain — what a typed head generates from, and checks against.

**New:**

> - **`SortDomain` declares `fill` and `check`** (user, 2026-12-19: "In such case, we should remove
>   Fillable"; proposal 067 is withdrawn). The loader derives `SortDomain` for every sort with
>   constructors, one clause per constructor. Its `fill` IS the sort's domain — what a typed head
>   generates from, and checks against — and its `check` walks a bound value.

**060 now** (§2.3, the per-field table, last row):

| field's type | example | filled by | the provision |
|---|---|---|---|
| a concrete type | `box(c: Colour, n: Int64)` | that type's `Fillable` | holds only if it has one |

**New:**

| field's type | example | filled by | the provision |
|---|---|---|---|
| a concrete type | `box(c: Colour, n: Int64)` | that type's `SortDomain` | holds only if it has one |

**060 now**, two sentences the new text drops (§2.3, "A primitive has no cases"; the decided
`<Sort>.domain` item):

> A hand-written `Fillable` (067 §4's builder) is a `Fillable` and not a
> `SortDomain`, so it is accepted where `Fillable` itself is required.

> A hand-written `Fillable` is untouched: it is not a `SortDomain`, and is for fills other than a
>   type's domain (067).

Kept as history: the quote "`Int64` provides `Fillable`, not a `SortDomain`" (a decision's first
wording), and "Resolving `SortDomain[?]` to the `Fillable` of ANY value instead" (a reading that
was refused).

**Why:** `Fillable` is removed (user, 2026-12-19).

### 1.5 A type read off a value (060 §2.2's last two bullets; §3; one worked example)

**060 now** (§2.2):

> - **A sort that defines its own domain** provides `SortDomain`'s `fill` (§2.3's decided
>   item). Not built: today a 1-ary relation `domain(?x)` written in the sort's body is
>   read as it, its clauses are not generated from, and a parameterised sort's written
>   one is refused.
>
> - **A free type is read off the value, not guessed.** With `?x` bound, the value fixes
>   its own type (WI-578) and the fill runs at it. With `?x` unbound and the type still
>   free, the goal delays and residualizes: there is no one domain to range over, and
>   listing every type's would enumerate types.

**New:**

> - **A sort that defines its own domain** writes a `SortDomain` provision (077 §9):
>   `provides SortDomain[T = Hue] where rule fill(hr) :- true rule fill(hg) :- true end` makes
>   `Hue`'s domain `hr` and `hg`.
> - **A free type is fixed by the citation, never read off the value** (060.1 §9). A citation
>   that leaves a column's type variable unfixed is refused at load, naming what to write.

*The two phrases* (the user, 2026-12-20: "why 'nerver read off the value;  is differ fron 'never
guessed'. ?", "What means. 'read off the value'. ?").

- A *free type* is a type variable that nothing in the program fixes.
- *Read off the value*: the call runs, the value is bound, and the type is taken from the value.
  `1` gives `Int64`; `red` gives `Colour`, the sort of its constructor.
- *Guessed*: the value is unbound, and the types are tried one after another.

060 now does the first and never the second: with the value unbound, the goal waits. The new text
does neither. The goal must write the type, and a goal that does not is refused at load, so there
is nothing left to guess. Measured (`typestep.anthill`, `typestep-open.anthill`, `today.txt`):

```anthill
  fact holder(h: wrap(1))                              -- a Holder[E = Int64]
  fact holder(h: wrap(red))                            -- a Holder[E = Colour]
  rule intH(?w) :- Holder[E = Int64].holder(h: ?w)     -- the goal writes the type
  rule anyH(?w) :- holder(h: ?w)                       -- the goal writes no type
```

`intH(?w)` answers `wrap(v: 1)`. `anyH` is refused at load: "this goal over `holder`'s facts leaves
its type open … and reads no type off a value: write the type in the receiver bracket,
`Holder[E = …].holder(…)`". Under 060 now, `anyH` would look at each fact's value and take `E` from
it.

This is what is built. Decision 11 of the redesign (§2.1) reads one thing off a bound value again:
its constructor, to choose among a rule's clauses. It does not read the value's type arguments. The
sentence for the rewritten 060 has to say both.

**060 now** (§3):

> - Every generated `find_dictionary` needs an anchor that grounds the spec's
>   parameters at run time — a projection source for the carried types. The
>   delivered guard tier admits one anchor: a covered body call (the witness).
> - `?x: T` on the head is the second anchor: its type test reads `?x`'s carried
>   type, so `T` is grounded by projection from the head argument — and any
>   `require[Spec[T]]` in the clause compiles against it.
>
> ```anthill
> -- T anchored by the head annotation; no witness call needed
> p(?x: T, ?y) :- ?d = require[Eq[T]], f(?x, ?y, ?d)
> ```
>
> So for a spec-constrained `T`, the annotation's generated goals bring up **both**
> the constraint (conformance) and the dictionaries (the requirement channel) — one
> declaration, one compilation rule, two reads at run time.
>
> **The anchor rule (loud, not silent):** a `require[X]` with *no* anchor — no covered
> body call and no typed binding of X's parameters — has nothing to project from and
> is **refused at typing** (the guard tier's "cannot be grounded" error, extended),
> never left to delay forever.

**New:**

> - Every generated `find_dictionary` needs its spec's parameters fixed. The citation fixes them
>   and passes the dictionary (073 §6.2, 060.1 §9); nothing is projected from a value at run
>   time. A covered body call (the witness) is one way the clause names them.
> - `?x: T` on the head names `T` for the clause, so any `require[Spec[T]]` in the clause
>   compiles against the type the citation fixes.
>
> ```anthill
> -- T anchored by the head annotation; no witness call needed
> p(?x: T, ?y) :- ?d = require[Eq[T]], f(?x, ?y, ?d)
> ```
>
> So for a spec-constrained `T`, the annotation's generated goals bring up **both**
> the constraint (conformance) and the dictionaries (the requirement channel) — one
> declaration, one compilation rule, two reads at run time.
>
> **The anchor rule (loud, not silent):** a `require[X]` at a type no citation fixes — no
> covered body call and no typed binding of X's parameters — is **refused at load** (the guard
> tier's "cannot be grounded" error, extended), never left to delay forever.

**060 now** (§2.3, "How `fill` is threaded", the worked example):

> opens: the guard reads `T` off the value and holds;

**New:**

> opens: the guard checks the value against `T` and holds;

**Why:** 060.1 §9; 073 §6.2; 077 §9.

### 1.6 A head column with no written type (a section 060 does not have)

**060 now:** nothing. §2 covers a column whose type is written, `?x: T`.

**New** (060 §2.4):

> ### 2.4 A head column with no written type
>
> This proposal covers a column whose type is written. A column with no written type has the type
> its clause's typing gives it; what it runs today is in kernel-language §5.3 and §8.1. The user
> decided, 2026-12-20: "untyped column with no written check -- should be refused at load". The
> rule is being designed in `../design/060-rewrite.md`.

**Why:** the user asked, 2026-12-20, "In 060.2. described typed or untyped head ?": typed only.

## 2. The redesign

### 2.1 Decided so far (user, 2026-12-20)

1. A walk of a value at a boundary is written in the program ("full traverse is 'invisible' … we
   should make operation explicit").
2. One rule for any type, with no list by kind of type ("077 can't list *every type*").
3. A typed head column's fill stays: it lists the values of an unbound column ("fill should list").
4. That fill tests a value the body bound, as today ("A, so fill do also check when we have
   non-var. Ok, I think current behaviour is ok").
5. A generated walk does not touch the native stack limit ("Generated List traverse should not
   touch stack limit"; feedback on WI-20261208-JPR49).
6. A column with no written type and no written check is refused at load ("untyped column with no
   written check -- should be refused at load").
7. The test moves to the caller ("Let move in the caller", after §2.4). A typed head column
   compiles to its body, then its fill: `rule p(?x: T) :- body` becomes `rule p(?x) :- body,
   SortDomain[T].fill(?x)`. In a clause body, the load refuses a call that passes a value nothing
   proves. This is 060's first meaning of a typed head (060 §2.3, user, 2026-09-25), with the
   proof at the caller added. *The lowering "its body, then its fill" is corrected by
   decision 29: a value the column gets is tested at the moment it gets it.*
8. An untyped rule's column has no type: reading B (§2.3). The user: "about example with color -
   reading B". A rule that hands its column to a typed rule writes the column's type:
   `rule anyC(?x: Colour) :- colour(?x)`.
9. An operation's parameter is a typed position (3.5): "Yes, operational parameter should be typed
   place." A rule that hands a head variable to an operation writes that variable's type.
10. The choice among a rule's clauses by column type moves to load time, and it is built before the
    check in front is removed (§2.6): "So, it's why was check ..... ohh, so choice should be moved
    to the load type, before removing check". The two-clause example keeps working: "this example
    should work".
11. Where only the value at run time decides which clause a call takes, the index chooses it by the
    value's constructor (§2.6, §2.7): "Index by constructor". A literal's kind counts as its
    constructor (read so, since the user's `p` example must keep working when its value comes from
    a fact). An unbound value reaches every clause, and each clause's fill gives values of its own
    type. **Withdrawn by decision 17**, but for its last sentence: the call it chose a clause for
    is a load error.
12. One mechanism for facts and rules: "But we should have no different mechanism for rules and for
    facts." (§2.8)
13. A typed head is one real kernel term with three parts,
    `anthill.kernel.TypedHead(relation, argument types, arguments)` (§2.9; the whole design in one
    place, §2.10). The user: "Having something like anthill.kernel.TypedHead. is more maintanible.",
    "key is a bad name.   argument=types we can say.", "Now: `TypeHead(realtion, argument_types,
    argument-names)`", and, asked to record it with the third part holding the rule head's
    arguments as written: "Yes, record it". The hash as an optimization is a separate question:
    "maybe hash-based optimization leave as separate question".
14. A fact's argument types are the types of its values (§2.10, point 3): `fact seed(5)` is
    `TypedHead(seed, types(Int64), args(5))`. Asked "Should a fact's `types(…)` hold the types of
    its values?", the user: "yes". **Withdrawn by decision 18** for a fact with no declared type.
15. Every clause is stored in the three-part form, a rule with no typed column too:
    `rule r(?a, ?b) :- …` is `TypedHead(r, types(?, ?), args(?a, ?b))` (§2.10, point 2). Asked
    "Should a rule with no typed column be stored in the same three-part form?", with the same form
    recommended, the user: "Rule with no typed columns - agree".
16. The type a fact holds is passed on to the later goals of the same clause that use the same
    variable (§2.10, point 4a). In `rule which(?v, ?y) :- seed(?v), p(?v, ?y)`, the fact `seed(5)`
    holds `Int64`, and the goal `p(?v, ?y)` is then asked at `Int64`. The other way shown was that
    the second goal reads the type off the value again. Asked "Should the type a fact holds be
    passed on to the next goals of the same clause?", the user: "Yes, pass it on". By decision 12
    the same holds for a clause of a typed rule: the head a goal matched gives its column's type
    (my reading). **Withdrawn by decision 17.** The question reached the user without its
    context, and the user then said: "i not sure, that I replies ciorrectly". The full question is
    §2.11. After reading it the user asked whether an untyped rule is typed at all (§2.12).
17. A bound value whose type the load cannot find is not passed to a typed rule: the clause is a
    load error (§2.12, way 3). `rule which(?v, ?y) :- seed(?v), p(?v, ?y)`, over `fact seed(5)`
    and `fact seed("a")`, with `p` at `Int64` in one clause and at `String` in the other, is
    refused at load. The user: "We shoukd type,  because p is typed. But this would be refused by
    rule,  that we can't pass untyped variable to typed rule.    If we want infer type,  we can't
    do it because we have two variant for p(?v,?y)", then: "So, this will be compile-time error,
    can't infer type for ?v for call p(?v,?y) when calling typed rule". So everything about types
    is decided at load. No fact passes a type on while the program runs (decision 16), and no
    value's constructor is read (decision 11). The program writes a clause for each type, with a
    check, or a typed rule over the facts (§2.12, point 3).
18. A fact with no declared type is untyped (§2.13, way A). Its columns prove nothing, as an
    untyped rule's columns prove nothing, and its argument types are `?`: `fact seed(5)` is
    `TypedHead(seed, types(?), args(5))`. `rule ints(?v) :- seed(?v), isInt(?v)`, with `isInt` at
    `Int64`, is refused at load, though the load can infer that `?v` must be an `Int64`: nothing
    proves the value from `seed` is one. The program writes a check before the call, or a typed
    rule over the facts. A fact of an entity keeps the types its entity's fields declare. The user:
    "but fact are untyped", and on §2.13: "Agree with A".
19. A bridge from the untyped world to the typed one may be built, and its use is written in the
    program (§2.14). The user, on the program with two variants of `p`: "actually we can construct
    bridge between typed and untyped world,  which will answer both p variants.    But I prefere,
    that usage of this bridge will be explicit". On my reading of it (§2.14): "Yes,  something
    like this.   We support hight-order rule fragment, so it can be   bridge(p,  ?v, ?y) or
    untype(p)(?v, ?y)". So it needs no new keyword: it is written with the higher-order rules the
    language has. Its design is a proposal of its own, later: "proposal for this later." The user
    then asked "better design bridge now or later as separate proposal>?"; my answer is later
    (§2.14, point 5).
20. A type in the rule head proves the value the caller passed. It does not prove a value that a
    goal of the body gives (§2.15, way 1). A typed column of the clause is proven until a goal of
    the body has its variable at an untyped column. After that goal it needs a written check, as
    any value from an untyped column does. `rule ownBig(?v: Int64) :- seed(?v), gt(?v, 3)` is
    refused at load. It loads with `SortDomain[T = Int64].check(?v)` written after `seed(?v)`, or
    with the value taken through `rule seedInt(?v: Int64) :- seed(?v)`. One sentence of
    kernel-language §5.3 changes with it ("or with the head's bound"). The user: "yes,  way 1".
    **Taken back by decision 30.**
21. The result of a host operation is proven at its declared type, as any operation's result is
    (§2.16, way 1). Nothing tests it, in a clause or in a query. A host function that returns a
    value outside its declared type is a fault of the host function. A debug switch, off by
    default, tests each host result against its declared type. At a result that is not of that
    type it prints a diagnostic and fails. The user: "yes,  also let introduce debug flag,  which
    will do check (and output diagnostic and fail is result is invalid), but will be disabled by
    default." I read "fail" as: the run stops with an error, not a goal with no answer. The
    switch's name and form are not chosen. The sentence of kernel-language §5.3 "A value from
    outside is checked where it enters …" goes with this: the query `memX(5, junk())` answers
    unless the switch is on.
22. **Taken back** by decision 23 (the user, 2026-12-20, after "we need ability to write SortDomain", §2.19 and §2.20). Kept here as the record. A sort with constructors may not write its domain (§2.17, way 4). Its domain is always the one
    the load derives from its constructors. So "is a `Hue`" has one meaning, at load and when the
    program runs: built by `Hue`'s constructors. `isHue(hb)` holds, and no check runs for a value
    the program wrote. A subset of a sort is written as a rule over the sort. The user raised it:
    "I'm not sure that we should run check,  because hb is entity of Hue.  Why isHue(hb) is wrong
    ? Can we refuse user SortDomain  for sort with constructors ?", and decided: "ok,  let it will
    be way 4". It withdraws, for a sort with constructors, two rules of proposal 077: "A sort that
    defines its own domain writes its provision" (§1), and "A written domain may list fewer values
    than its type has, and a typed column then answers only those" (§9, user, 2026-12-10). The
    texts of 077 and of kernel-language §5.3 that use `Hue`'s written domain change when the new
    text is applied. Closed by it: 3.12, and §2.4's open point b.
23. A type is its check (§2.20, point 3). "`v` is a `T`" means that `SortDomain[T = T].check(v)`
    holds. A sort may write its domain, with constructors or without. A hand-written domain is how
    a refined type is written. The load runs the type's check on each value the program writes at
    a typed position. The check holds: the value is proven. It fails: a load error. It waits on a
    variable: no proof, and the program writes the check. At a derived domain the check never
    waits once the parts are proven. The user: "But actually,  we need ability to write
    SortDomain. So,  maybe back previous decision,  and think,  that if we have SortDomain then
    check is also derived from SortDomain ?", "Yes,  refined types is user-based SortDomains",
    "And this means, that we should call check on any untyoed constants", and, asked whether
    decision 22 is taken back: "ok,  so - can look on draft?". I read that "ok" as yes. With it,
    077's two rules stand as they were (§1, a sort that defines its own domain; §9, a written
    domain may list fewer values). 3.12 and §2.4's open point b are closed this way: `litB` is a
    load error, and `litR` loads. Later, in a proposal of its own: a refined type over another
    sort, such as `OddInt` over `Int64`. Not solved: an operation body that builds a value of a
    sort with a written domain from a variable part.
24. A goal that knows only a wider sort, and a clause at a sort that refines it: a load error
    (§2.21, way 1). The user, 2026-12-20: "way 1 for point 1". Over `sort Figure`, `enum Square
    requires Figure` and a rule `kind` with a clause at `Figure` and a clause at `Square`, `rule
    viaFig(?f: Figure, ?k) :- kind(?f, ?k)` is refused: the load cannot tell whether the clause at
    `Square` takes `?f`. The program writes the choice, as a pattern in a clause body (`?f <=>
    square(s: ?)`, which loads and answers today) or as a written check at the narrower sort
    (refused at load today; new work). With it the choice among clauses is one rule: for each
    clause the load finds "yes" (every value of the goal's type is of the column's type: the
    types are the same, or the goal's refines the column's; the goal reaches the clause), "no"
    (the two types share no value: it does not) or "it cannot tell" (a load error). `which` (decision 17) is the third outcome, for a value with no type. The first two
    outcomes keep today's answers: `kind(square(s: 2), ?k)` answers `"figure"` and `"square"`,
    and `kind(disc(r: 1), ?k)` answers `"figure"`. I wrote those two as proposed, and the user was
    asked about `viaFig` only.
25. A custom domain of a sort with constructors should mean a constructor with a proof (§2.22).
    The user, 2026-12-20: "Hmm,  custom SortDomain. should mean constructor with proof.   I.e.
    shpuld be something lile. entity pair(a: Colour, b: Colour) requires a != b .   But this is not
    implemented yet.   We can now refise,  and add to implementation ticket of propsoal 072". That
    is proposal 072 (constructor contracts: `requires` and `ensures` on an entity declaration), a
    draft of which nothing is built; its implementation ticket is WI-20261017-WPBXQ, and the note
    is added there. For now: an operation body that builds a value of a sort with a written domain
    from a part the load cannot decide is refused at load (§2.22, way 1). My reading of "we can now
    refuse": the operation is refused, and a sort may still write its domain by hand, as decision
    23 says. The other reading, that the hand-written domain is refused too until 072 is built, is
    §2.22, point 8. Confirmed by the user, 2026-12-20: "reading 1".
26. Follows from decisions 7, 23 and 24; no new rule (§2.18, point 6). Where a sort that other
    sorts refine writes its domain by hand, "refines" is no proof: a value of the narrower sort,
    passed at the wider one, is the third outcome of decision 24. `rule viaCircle(?c: Circle) :-
    isShape(?c)` is a load error where `Shape` writes its domain, and the program writes the check
    at `Shape`. Told to the user, 2026-12-20; not a question asked of them.
27. `SortDomain` is proposal 077's. The user, 2026-12-20, on my plan to make the `SortDomain` text
    a part 060.3: "about SortDomain - we have 077 proposal". So there is no part 060.3. What this
    rewrite decides about `SortDomain` goes into 077 as six changes, listed in the draft after its
    §10 as "077 now", "New", "Why". The new 060 keeps what is about a typed position (the draft's
    §8, "A value the program writes") and points to 077. Not applied; it waits for the user's
    approval with the rest.
28. A variable that a goal of the body has at an untyped column has no proof, wherever that goal
    is written (§2.26, points 6 and 7). The user, 2026-12-21, on `rule viaUseLen(?x) :- useLen(?l,
    ?x), src3(?l)`: "useLen(?l, ?x) will be refised at compile time as call of typed rule with
    untyped variable without check"; "The check (untyped called typed) shoud be perform at compile
    time, not in run-time"; "during typing compiler will discover call without proof". And "yes"
    to the rule as point 6 words it. It replaces the draft's sentence "A variable that no earlier
    goal binds needs no proof". It changes one line of decision 20: there the order of the goals
    counted, and `rule ownFirst(?v: Int64) :- isInt(?v), seed(?v)` loaded; now it is refused, as
    `seed(?v), isInt(?v)` is. Written into the draft's §3. Two sentences beside it there are my
    reading of what follows, and the user has not seen them as such: the clause's own untyped
    column counts as an untyped column, and what `<=>` joins with such a variable has no proof
    either. What the rule does not cover is §2.27. *Corrected 2026-12-21 (§2.30): the first of
    the two is decision 6, which the draft's §2 says with `viaColour` and `len`. Only the second,
    on `<=>`, is my reading; it was shown to the user in §2.30 and is confirmed: decision 34.*
29. A value that a typed column gets is tested at the moment it gets it. Where the column has no
    value when the body ends, the fill lists (§2.27, points 3 and 6a). The user, 2026-12-21, on a
    rule that I had lowered by hand and shown as a program: "or you think, that when we do
    lowering tyoped rules to untyped, we can put received untyped rule in tyoed context again. But
    not, the goal of type analysis is prevent leakage". And "yes" to the correction of the draft's
    §1. It corrects the lowering that decision 7 wrote, "the body, then the fill": after that
    lowering a goal that waits for the variable was given a value before the test (measured with
    every typed rule lowered by hand, `tickets/wake8-l.anthill`). The test in front of the body is
    what today's build has. Applied to the draft: item 1 of its rule, §1, and the sentences of §3,
    §5, §8 and of the 077 changes 3 and 4 that said "the fill tests the value after the body". The
    draft no longer writes a lowered rule: it says in words what runs. It takes away the reason of
    decision 20 (§2.28; decision 30).
30. A variable that the rule head types is proven in the whole body (§2.28, way 1). A goal of the
    body may have it at an untyped column: every value it gets is tested at the moment it gets it
    (decision 29). `rule own(?l: List[Int64]) :- src(?l), isInts(?l)` loads, in either order of
    its goals, and so do `ownBig` and `ownFirst` of decisions 20 and 28. Decision 20 is taken
    back. Decision 28 stays for a variable that the rule head does not type. The sentence of
    kernel-language §5.3 stays as it is ("or with the head's bound"). The user, 2026-12-21, to
    "Section 2.28, point 7: shall `own` load (way 1)?": "ok, now can commit and push," and then
    "Are exists other open questions?". I read the "ok" as the answer to that question; it is
    said so to the user in the same turn. Measured: `tickets/own-after29.anthill` (`Int64`, with
    an operation that reports a wrong value) and `tickets/own-list-after30.anthill` (the draft's
    list example; `own(?l)` and `ownLate(?l)` each answer `[1, 2]`). Applied to the draft's §3
    and §9; its §10 point 7 is gone.
31. Narrowing is `rule narrow[A](?x, ?y: A) :- ?y <=> ?x`: the tested value goes to a second,
    typed variable. `?:` is its short sign (§2.25; both are the user's proposals). The user,
    2026-12-21, to the row "`narrow[A](?x, ?y: A)` as the way to narrow, and a short sign for it
    (`?:`)" of the list of open questions, which named §2.25, point 7: "2 - yes". Not covered by
    that answer, because the row did not say it: that the draft's proof line "tested by a written
    check" is removed (the second half of the question at point 7). A written check at a clause's
    type parameter is a proof in today's build (077 S3b; kernel-language §5.3, "with a check at
    the parameter, or with the head's bound"), so removing the line takes a built rule back. It
    is asked on its own (§2.31, asked 2026-12-21). Decided there: the line is removed (decision
    35), and `narrow` is written into the draft's §3 to §5 and §8 (§2.32). The exact reading of
    `?x ?: A` was asked in §2.33. *The sign is dropped: decision 36.*
32. A goal that no clause applies to is the search's matter: 060 adds no refusal at load for it
    (the draft's §10, point 3a). The user, 2026-12-21, to the row "A goal that no clause applies
    to, `p(true, ?y)`: no answer, or a load error?": "3 - I think it is resolver question and we
    already have answer (something like undecided)". Measured the same day
    (`tickets/no-clause.anthill`, over the two clauses of `p` at `Int64` and at `String`):
    `p(true, ?y)` and `rule q(?y) :- p(true, ?y)` each print "no solutions", with no note that
    the search is incomplete. So today's answer is "no answer", and not "undecided"; told to the
    user. Ticket WI-20261207-BGPXB, which asks for a refusal where all clauses of a rule have one
    type at the column, stays a ticket of its own.
33. A new variable is not passed to an operation: the load refuses the call, and says to write
    first the goal that gives the value (§2.29, way 1). The user, 2026-12-21: "1 - way1". `rule
    opFirst(?x) :- ?x <=> inc5(?n), ownI(?n)` is refused. `opLast` (the goal that gives the value
    comes first) and `opInRule` (the call is inside a typed rule) load, and each answers `6`
    today. It is §3's general rule with no exception at an operation: an operation has no fill,
    and no test in front of its body. It also settles the one order of `narrow` that §2.27,
    point 5 measured wrong: `?x <=> len2(?m), src3(?v), narrow(?v, ?m)` is refused, since `?m` is
    new at `len2(?m)`. Applied to the draft's §3 and §9; its §10 point 6 is gone.
34. What `<=>` joins with a variable that has no proof has no proof either: another variable, a
    part of it, or a value built of it (§2.30, sentence [2]). The user, 2026-12-21, to "Row 5
    (section 2.30, point 5): shall `viaAliasLate` be refused at load, as `viaSrcLate` is?":
    "yes", and then "(its about 5)". So `rule viaAliasLate() :- isInts(?m), ?m <=> ?l, src(?l)`
    is refused. A variable that the rule head types stays proven, whatever `<=>` joins it with:
    that is decision 30, and it is the body of `narrow`, `?y <=> ?x`, where `?y` is typed by the
    rule head. The draft's §3 says both now, and has `viaAliasLate` beside `viaSrcLate`.
35. A written check is no proof: only a typed column gives a variable a type (§2.31, way 2). The
    user, 2026-12-21: "way 2"; then "one moment" and three questions ("biut when SortDomain.check
    is first ?", "Now,  type of x is inferred from check", "is narrow itself will work?"; answered
    in §2.31, point 9); then, to "Section 2.31, point 10: does "way 2" stand, so that a written
    check is no proof and the program writes `narrow`?": "yes". So `rule viaCheck(?r) :- src2(?x),
    SortDomain[Int64].check(?x), ?r <=> inc5(?x)` is refused at load, and the program writes
    `rule viaNarrow(?r) :- src2(?x), narrow[Int64](?x, ?y), ?r <=> inc5(?y)`. A written check
    stays a goal that tests. Measured beside it: a check written first does not protect a call
    written before the goal that gives the value, and `narrow` in the same place does. Taken back
    by it: the built rule that a written check proves a value at a type parameter of the clause
    (077 S3b; kernel-language §5.3, "with a check at the parameter", approved 2026-12-19). That
    file is changed when the rewrite is built. Where decisions 6, 18, 23, 24 and 26 say that the
    program writes the check, the program narrows the value. Written into the draft: §2.32 lists
    each passage, old and new.
36. The sign `?:` is dropped (§2.33). The user, 2026-12-21, to "Section 2.33, point 7: is `?x ?:
    Int64` the value of `?x` tested as an `Int64` …?": "Let drop  ?:   (I have thinking,  that ?:
    is a lexem)". So decision 31 keeps its first half only: narrowing is `narrow[A](?x, ?y)`,
    written by its name. My reading of the reason: the user took `?:` for one token, and it is not
    one, because `?: Int64` is read today as a variable with a type and no name (§2.33, point 3).
    Applied to the draft: §10's point on the sign is gone, and §9 has a line on it.
37. The draft's §3 has no list of its own of what proves a value. It points to the typing of a
    clause, which kernel-language §5.3 says: a value is proven at a type if that typing gives it
    the type (§2.35, way A). The user, 2026-12-21, first: "I'm not sure, that we want to duplicate
    type deduction here." Then, to "Section 2.35, point 9: is this what you mean — the draft's
    section 3 has no list of its own, and points to the typing of kernel-language section 5.3?":
    "ok". The rules that are 060's own stay in §3: decisions 6, 28, 30, 33, 34 and 35. The two
    sentences of §2.34, point 1, are not written: the typing already gives `?r` of `twice` and
    `?a` of `viaDuo` their types. Applied to the draft: the six passages of §2.35, point 5, and a
    line in §9.

### 2.2 The rule they give

> **A walk runs only where the program writes it.** That is a written `SortDomain[T = X].check(?x)`,
> or a type written on a head column, whose `fill` lists an unbound value and tests a bound one.
> The kernel adds no walk.
>
> **A value reaches a typed position only with a proof of its type.** A typed position is a goal's
> typed column, or an operation's parameter (see 3.5). The proof is that the value comes from a
> position of that type, or that a written check stands before it. Where nothing proves the type,
> the load refuses the clause and names the check to write.

What it removes:

- **The check in front of a typed column (§1.2).** (The guard goes in any case, by 077: §1.2's
  notes.) A call whose argument is proven runs no check, as today. A call whose argument has a value that nothing proves is refused at load. The fill
  stays (rule 3). Where the argument has no value yet, the callee's fill gives it values, unless
  the caller's own typed column will (§1.2: `outer(?x)`).
- **All four cases of §1.3.** One rule replaces the list by kind of type.

What a query writes is typed at load already (3.7), so it needs no walk at run time.

### 2.3 Two readings of an untyped rule in a typed context (the user's; decided: reading B)

What proves a value's type depends on what a column of an untyped rule is. The user named two
readings.

**Reading A: an untyped rule is a rule with type parameters.** Its clauses' typing gives each
column a type. Each variable left in those types is a type parameter of the rule. A citation fixes
the parameters and passes `SortDomain[U]` for each one ("then they should pass SortDomain[U] for
each type parameters"). The rule itself runs no check and no fill. A column's inferred type is a
proof, as a written one is. A column has no type only where the clauses give it two, as in 3.3.
A value from such a column reaches a typed position only through a written check (rule 6).

Part of this is built: §8.1 already reads an inferred type's variables as the clause's own
parameters, opened per citation, and a citation must fix them (`lenAll`'s refusal). What changes
is that nothing runs.

**Reading B: an untyped rule knows nothing of its columns.** A value passed into it loses its type,
and a value coming out of it has none. Inside the rule, a head variable handed to a typed position
needs a written check (rule 6). Outside it, a typed caller must check what it gets back, in
writing, before it uses it at a type. A typed head's fill after the body is such a check.

The two readings differ only inside an untyped rule and at its callers. §3 marks where.

### 2.4 The test in front of the body: in the callee, or at the caller (decided: at the caller)

**Decided** (user, 2026-12-20): "Let move in the caller" (§2.1, decision 7).

The user, 2026-12-20: "before the body, the guard and SortDomain[T].check(?x); -- what guard ?
Why we run SortDomain.check ? … SortDomain.check needed for typed column, when we call typed rule
from untyped. But maybe better do this check on call-side (i.e. refuse passing untyped variable
into typed call), then check will not needed. What you think? Lets compar pro and cons?"

**What runs today.** A typed column compiles to four goals (`typing/rules.rs`,
`install_typed_head_domain_goals`):

```text
rule p(?x: B) :- body    ≡    rule p(?x) :- __domain_guard(?x, B), SortDomain[B].check(?x),
                                            body, SortDomain[B].fill(?x)
```

- **The guard**, `__domain_guard`, is the type test WI-742 built before `SortDomain` had a
  `check`. It is shallow: it reads the outer type of the value. `hb` passes it at `Hue`, and
  `cons(head: 5, tail: "junk")` passes it at `List[T = Int64]`. It waits while the value has an
  unbound variable in it. 077 already removes it after step 6e (amended 2026-12-14).
- **The check** was decided in 077's open question 8 (user, 2026-11-27): "a trusted call runs
  nothing; a call that is not trusted runs the deep `check` in front of its body and the `fill`
  after it". The reason given there: "everything inside the body is passed on as trusted, so this
  is the one place a mistyped inner part is stopped".
- **A trusted call** runs none of the three (WI-20261124-YFD7F). A call is trusted where its
  caller proves the argument (§1.2). A literal is a proof only at a sort whose domain is derived
  from its constructors (`typing/trusted_columns.rs`): a written domain may leave values out.

Measured (`callside.anthill`). `Hue`'s written domain lists `hr` and `hg`, and leaves out `hb`.

```anthill
rule isHue(?h: Hue) :- true
rule litQ() :- isHue(hb)
fact palH(hr)
fact palH(hb)
rule fromFact(?h) :- palH(?h), isHue(?h)
rule orderG(?h) :- isHue(?h), palH(?h)
rule fromFactT(?h: Hue) :- palH(?h)
rule fromFactC(?h) :- palH(?h), SortDomain[T = Hue].check(?h), isHue(?h)
```

| query | answers today | what refuses `hb` today | at the caller (reasoned, not built) |
|---|---|---|---|
| `isHue(hb)` | none | the check in front of `isHue`'s body | the fill after `isHue`'s body: none |
| `litQ()` | none | the same check: the literal is no proof at a written domain | refused at load, or `hb` tested at load (open point b) |
| `fromFact(?h)` | `hr` | checks nobody wrote | refused at load: write a check or a type |
| `orderG(?h)` | `hr` | `palH`: `isHue`'s fill gives `hr` and `hg` | loads; `hr` |
| `fromFactT(?h)` | `hr` | `fromFactT`'s fill, after the body | loads; `hr` |
| `fromFactC(?h)` | `hr` | the written check | loads; `hr` |

**The two designs.**

- **In the callee (today).** The callee tests every value it is given that its caller did not
  prove. A caller may pass anything.
- **At the caller (§2.2, and the user's proposal).** The load refuses a call that passes a value
  nothing proves, and names the check to write. The callee has no guard and no check in front:
  only the fill after its body, which runs where the caller passes a variable nobody fills.

**For the caller design.**

1. No walk runs that the program does not write (decision 1). Today `fromFact` tests `palH`'s
   value with checks nobody wrote.
2. A value a typed rule cannot take is a load error, not a missing answer. Today `fromFact(?h)`
   drops `hb` and says nothing. Refused at load, its author writes `fromFactC` or `fromFactT`,
   and the program says what it does.
3. One test, not two. The callee runs its body, then its fill. The check in front, the table of
   what a call runs by its argument (§1.2), and the four kinds of §1.3 all go. (The guard goes in
   either design, by 077.)
4. Less work at run time. Today `anyC(?x)` takes 49 steps where `outer(?x)` takes 19
   (`modes.anthill`): `anyC`'s hidden check tests each colour `colour`'s fill made.
5. It is the rule already decided for a clause's own type parameter (2026-12-19, `go2`): "nothing
   the clause writes proves `?x` has type `A` … check it first, `SortDomain[T = A].check(?x)`, or
   declare it in the head, `?x: A`".

**Against the caller design.**

1. More to write. Under reading B, every untyped rule that hands its column to a typed rule
   writes a check or a type, even `rule anyC(?x) :- colour(?x)`, which may never be handed a value
   (3.4). Under reading A, most of these load: the inferred type is the column's type, and
   `anyC`'s callers prove it.
2. Goal order decides whether a clause loads. `fromFact` and `orderG` have the same goals and
   answer the same today. At the caller, `orderG` loads (`isHue` fills a fresh variable, `palH`
   tests it) and `fromFact` is refused (`palH` gives a value nothing proves at a written domain).
3. A query's value is tested after the body, not before. `isHue(hb)` runs the body, then the fill
   refutes `hb`; meanwhile the body's own calls trust `hb`. A body that does much work does it for
   nothing. A query's value is typed at load (3.7), so this happens only outside a written domain.
4. Some values have no proof and always need a written check: a relation whose clauses hold two
   types (3.3); a host's result, if it is not a proof (3.6); a literal or a fact at a written
   domain (`litQ`, `palH`).
5. How many programs it refuses is not measured (§5, item 6).

**Open, for the caller design.**

- a. Reading A or reading B (§2.3).
- b. A ground value (a literal, a fact) at a written domain: refused unless a check is written, or
  tested at load against the domain, where it is known.
- c. A written check proves a value; it gives no value. Over `rule colour(?x: Colour) :- true`,
  take `rule anyC(?x) :- SortDomain[T = Colour].check(?x), colour(?x)`. Called as `anyC(?x)`, the
  check waits on `?x`, and a call of `colour` that counted the check as proof would run no fill:
  no colour is given. So a check proves only a value an earlier goal binds. Where a head variable
  reaches a typed column, the load asks for the type on the column, `rule anyC(?x: Colour)`
  (reasoned, not built).

### 2.5 A rule's requirement: one keyword (decided: proposal 079 stands)

The user, 2026-12-20: "So, in new variant should be one form. requires X. ?" Today a rule
declares a requirement in three spellings, and `requires X` is refused in a rule, in the body and
in the head. Measured (`forms/`, the query `ints(?c)` over `rule ints(?c) :- cmp(1, 2, ?c)`):

| how `cmp` is written | answer |
|---|---|
| `rule cmp[A](?a: A, ?b: A, ?c) :- WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)` | `-1` |
| `rule cmp[A](?a: A, ?b: A, ?c) :- require WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)` | `-1` |
| `rule cmp[A](?a: A, ?b: A, ?c) :- require up: WeakOrd[T = A], up.compare(?a, ?b, ?c)` | `-1` |
| `rule cmp[A](?a: A, ?b: A, ?c) :- requires WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)` | syntax error |
| `rule cmp[A](?a: A, ?b: A, ?c) requires WeakOrd[T = A] :- WeakOrd.compare(?a, ?b, ?c)` | refused: read as a sort's `requires` goal (proposal 062) |
| `rule cmp[A](?a: A, ?b: A, ?c) :- WeakOrd.compare(?a, ?b, ?c)` | refused: "a rule takes no dictionary it does not declare" |

Where they are written: the bare form in 3 rules of the stdlib (`prelude/field.anthill`), `require`
in 88 lines of 21 test files, and neither in the examples or anthill-todo.

**Proposal 079 already chose the keyword** (draft, decided with the user 2026-12-04, not built;
missed in this record's first version of this section). `requires` replaces `require`, is written
after `:-`, in a rule's body and in a provision's condition, and stays optional. Four spellings are
one requirement (079 §3):

```anthill
rule cmp[A](?a: A, ?b: A, ?c) :- WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)
rule cmp[A](?a: A, ?b: A, ?c) :- requires WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)
rule cmp[A](?a: A, ?b: A, ?c) :- Up: WeakOrd[T = A], Up.compare(?a, ?b, ?c)
rule cmp[A](?a: A, ?b: A, ?c) :- requires Up: WeakOrd[T = A], Up.compare(?a, ?b, ?c)
```

So the head is not where it goes. **Decided** (the user, 2026-12-20): "We have set in requires X be
optional, if X is type." 079 stands: one keyword, `requires`, which may be left out where what
follows it is a type.
Why (the user): "it is for unification for syntax of horn clauses in conditional provision and
rules". A provision's conditions and a rule's body are both Horn clauses, and a spec goal reads the
same in both: `provides Eq[Pair] :- Eq[A], Eq[B]` and `rule cmp[A](?a: A, ?b: A, ?c) :-
WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)`.

**A provision's condition calls no rule.** The user: "So, it is impossible to call other rules from
provider conditions. and have rules other than require?" Kernel-language §8.7: "Each goal is a spec
instantiation over the declaring sort's own parameters (never an arrow, a tuple, or a value
goal)", or a named slot's provider, `O: Ord[T]`. The load solves the conditions when it chooses a
provider. The one `requires` that takes a relation goal is a sort's own line (proposal 062,
`requires is_entity_of(Trust, TrustLevel)`), which every instance of the sort must satisfy.

**Where conditions are written down.** Kernel-language §8.7, four paragraphs: *Conditional
provisions* (WI-869; proposal 058 §3.8, §4), *A condition on a named slot's provider*
(WI-20261130-C77F3), *A provision's conditions are in scope exactly for the members written in its
`where` block* (proposal 066), and the one after it ("A condition admits, it never ranks";
`ProvidesConditionInfo`; WI-1033). Proposals: 058 (accepted, landed), 066 (delivered), 078 (draft;
S0 and S1 built: a provision is a candidate where its conditions hold, preference facts order
providers), 079 (draft, not built: the keyword). None lets a condition call a rule. The user,
2026-12-20: "maybe we should extend them lately". Not decided.

### 2.6 Two clauses of one rule at two types of one column (decision 10: chosen at load, built first; decision 11: at run time, by the value's constructor)

The user, 2026-12-20: "let we have `rule p(x:Int, y: String) :- y <=> "Int"`, `rule p(x:String, y:
String) :- y <=> "String"` will this work ? Maybe is why we having check ? Can we move this check to
compile-time. (adding to discriminator tree types discriminator) ?"

Measured today (`overload.anthill`):

```anthill
rule p(?x: Int64, ?y: String) :- ?y <=> "Int"
rule p(?x: String, ?y: String) :- ?y <=> "String"
rule q(?y) :- p(5, ?y)
```

| query | answers today |
|---|---|
| `p(5, ?y)` | `"Int"` |
| `p("a", ?y)` | `"String"` |
| `p(?x, ?y)` | `"Int"` and `"String"`, each conditional: the guard and `domain` wait on `?x` |
| `q(?y)` | `"Int"` |

The load accepts the two clauses. The head is bare in the index (060 §2), so `p(5, ?y)` opens both,
and the check in front of the second clause's body refutes `5`. So the check also picks the clause.

Under decision 7 alone (reasoned, not built): `p(5, ?y)` from a query opens both, and the second
clause's fill refutes `5` after its body has run: right, but late. In `q`, the literal `5` is a
proof. Taken per call, it would let the second clause skip its fill and answer `"String"`: wrong.
Taken per clause, `5` proves nothing at `String`, the fill runs and refutes it: right, but late.

Two ways:

- **Choose the clauses at load (the user's).** Where the load knows the argument's type, the call
  opens only the clauses whose column it fits. `q`'s call opens the first clause alone. The load
  reads the type the typing gave the argument, never the value (060.1 §9). Where the argument has
  no type yet, `p(?x, ?y)`, every clause is opened, and each one's fill gives `?x` values of its own
  type. At a type parameter, the citation fixes the type, so the choice is made per citation.
- **One column type per rule.** All clauses of a rule have the same column types. A rule whose
  clauses depend on a type is a spec's rule member, one provision per type (077); the load chooses
  the provider by the type, as it does for an operation.
- **Mangled names (the user's).** "or have mangled names, but operation-type discriminator is the
  same, and mb cleaner". Each column type gives the rule's clauses a name of their own, `p` at
  `Int64` and `p` at `String`, and the load routes each call to one by the argument's type, as an
  operation is chosen by its type.

The user: "neet design and thinking". Not decided.

**The test that drives it today** (the user: "are we have test simular to example with p?").
`wi742_typed_relational_head_test.rs`, `a_typed_head_may_join_the_predicate_its_carrier_exposes`:

```anthill
sort Spec
  rule p(?x, ?tag)
end
sort A
  requires Spec
  entity a(n: Int64)
  rule p(?x: A, "from A") :- true
end
sort B
  requires Spec
  entity b(n: Int64)
  rule p(?x: B, "from B") :- true
end
fact seed(a(n: 1))
fact seed(b(n: 2))
rule which(?v, ?tag) :- seed(?v), Spec.p(?v, ?tag)
rule tag_of_a(?tag) :- Spec.p(a(n: 1), ?tag)
```

It asserts `tag_of_a(?t)` has one answer and `which(?v, ?tag)` two: "each clause then answers only
for its own carrier". No test has two clauses at two primitive types, as the user's `p` does.

`tag_of_a` is the user's `p(5, ?y)`: the load knows the argument is an `A`, so a choice at load
opens only `A`'s clause. `which` is not: `?v` comes from `seed`, which holds an `A` and a `B`, so the
load cannot know which clause a value takes. Under decision 7 as written, `which` is refused at load,
since nothing proves `?v`, and no one written check fits both clauses (reasoned, not built). Two
ways; decided: the first (decision 11; how the tree does it, §2.7):

- **The index chooses by the value's constructor** (the user's "types discriminator" in the tree).
  A column at a sort with constructors is matched as a head with that sort's constructors is:
  `a(n: 1)` reaches `A`'s clause alone. It reads the value's constructor, as any head pattern does,
  not a type.
- **The caller writes one clause per type, each with its check.** Then `which` must know every sort
  that joins `Spec.p`, which is what the join is meant to spare.

**The test of the choice** (the user, 2026-12-20: "let add example with compile-time choosing to
tests"). `wi742_typed_relational_head_test.rs`, `a_call_takes_the_clause_at_its_arguments_type`, over
`choice.anthill`'s program: the user's `p`; `q(?y) :- p(5, ?y)` and `qs`, where the load knows the
type; `which`, over `fact seed(5)` and `fact seed("a")`, where only the value does; `viaN(5, ?y)`;
and `len`, whose `List` clause runs `List.length` on its column. It passes today.

What the test in front of the body buys, measured with a temporary switch (not committed;
`choice-backout.txt`):

| query | as built | the test in front off, the fill after kept | every test off |
|---|---|---|---|
| `q(?y)` | `"Int"` | `"Int"` | `"Int"`, `"String"` |
| `which(?v, ?y)` | `5, "Int"` and `"a", "String"` | the same | 4 answers |
| `lenQ(?n)` | `0` | `0`, but `List.length` raised on `5`, and the search is marked incomplete | `0`, and a conditional answer |
| `lenL(?n)` | `2` | `2` | `0` and `2` |

So the fill after the body (decision 7) keeps the answers right without the test in front. It
refutes the other clause's answers, after that clause's body has run. What the test in front adds
today, and what the choice must give instead (decisions 10, 11), is that the other clause's body
does not run. In `lenQ` it faults, and a fault marks the whole search incomplete: a missing answer
is then undecided, not refuted.

**The same with no type written** (the user, 2026-12-20: "so now column type is inferred. But if we
have two heads with body, when inferred type is different, how it work?"). Measured today
(`twoinfer.anthill`):

```anthill
rule r(?x, ?y) :- ?x <=> 5, ?y <=> "int"
rule r(?x, ?y) :- ?x <=> "a", ?y <=> "str"
rule viaR(?y) :- r(5, ?y)
rule s(?l, ?n) :- List.length(?l, ?n)
rule s(?l, ?n) :- ?l <=> 5, ?n <=> 0
```

| query | answers today |
|---|---|
| `r(5, ?y)` | `"int"` |
| `r("a", ?y)` | `"str"` |
| `r(?x, ?y)` | `5, "int"` and `"a", "str"` |
| `r(true, ?y)` | none; the load does not refuse it |
| `viaR(?y)` | `"int"` |
| `s([1, 2], ?n)` | `2` |
| `s(5, ?n)` | `0`, with no `match_failed` warning |

Each clause is typed on its own. Where every clause gives a column one type, that is the rule's
column type, and the load checks callers against it: `len(5, ?n)` is refused (3.5). Where the
clauses give it two, the rule's column has no one type and callers are not checked: `r(true, ?y)`
loads and answers nothing. Each clause keeps its own hidden test (§1.3): in `s(5, ?n)`, the first
clause's test at `List[T = ?T]` refutes `5` before `List.length` runs, so no `match_failed` warning
appears, where `lenV` (3.5) shows one (reasoned from the missing warning).

Under reading B, no column gets a type from a body, so callers are never checked against one. If an
operation's parameter is a typed position (3.5), `s`'s first clause must write its column's type,
`?l: List[T = E]`, and `s` becomes this section's case: two clauses at two types of one column.
Without a choice made at load, `s(5, ?n)` would open the first clause, and `List.length` would fail
on `5` when it runs (reasoned, not built).

### 2.7 How the tree is organized today (then, below, the alternatives weighed before decision 13)

The user (2026-12-20): "But I read in 2.7 description of how it organized now, and can;'t understand
id". This is that description again, from the start. The new design is §2.10, and it does not need
this section.

**1. One tree holds every clause.** The knowledge base has one tree for all rules and facts (the
discrimination tree, `kb/discrim.rs`). A clause is stored by its head. The head is a term. The tree
stores a term as a path: the term's name, the number of its arguments, then its arguments from left
to right. At the end of the path is the clause.

```anthill
fact age("ann", 30)         -- clause 1
fact age("bob", 25)         -- clause 2
fact likes("ann", "tea")    -- clause 3
```

```text
age   → 2 arguments → "ann" → 30    → clause 1
                    → "bob" → 25    → clause 2
likes → 2 arguments → "ann" → "tea" → clause 3
```

The real paths have a few more steps of the same kind, such as the name of a named argument.

**2. A lookup walks the goal along the tree.** The goal `age("ann", ?n)` goes `age`, 2 arguments,
`"ann"`. Then it has an unbound variable, `?n`. A variable takes every branch at its place. Here
there is one, `30`. The lookup returns clause 1, with `?n` bound to `30`.

**3. A variable in a stored head matches anything.** `rule older(?a, ?b) :- …` is stored as:

```text
older → 2 arguments → (any term) → (any term) → the clause
```

**4. A rule's typed column: the type is not in the tree.** The load takes `: Int64` out of the head
and keeps it beside the clause.

```anthill
rule p(?x: Int64, ?y: String) :- ?y <=> "Int"        -- clause A
rule p(?x: String, ?y: String) :- ?y <=> "String"    -- clause B
```

```text
p → 2 arguments → (any term) → (any term) → clause A and clause B
```

Both clauses are at the end of one path. The goal `p(5, ?y)` finds both. Then each clause runs a
test in front of its body: is the value of `?x` of the column's type? Clause B's test fails on `5`,
and clause B is dropped. So for a rule, the test chooses the clause, and the tree does not (§2.6).

**5. A fact of a sort with a type parameter: the type is in the tree.** This is the "type step". It
is the one place where today's tree has a type.

**The type step, as built** (the user: "What is "type-step". which exists today ?"). Measured
(`typestep.anthill`, `typestep-open.anthill`):

```anthill
sort Wrap[T]
  entity wrap(v: T)
end
sort Holder[E]
  entity holder(h: Wrap[T = E])
end
fact holder(h: wrap(1))                              -- a Holder[E = Int64]
fact holder(h: wrap(red))                            -- a Holder[E = Colour]
rule intH(?w) :- Holder[E = Int64].holder(h: ?w)
rule colH(?w) :- Holder[E = Colour].holder(h: ?w)
rule anyH(?w) :- holder(h: ?w)                       -- in typestep-open.anthill
```

| query | answers today |
|---|---|
| `intH(?w)` | `wrap(v: 1)` |
| `colH(?w)` | `wrap(v: red)` |
| `anyH(?w)` | refused at load: "this goal over `holder`'s facts leaves its type open … A goal over facts selects them by their type (proposal 060.1 §9, §8.13), and reads no type off a value: write the type in the receiver bracket, `Holder[E = …].holder(…)`, or give the argument a type" |

The user, on this passage (2026-12-20): "About fact type -- I stll can't understand, we pass extra
parameter to fact ?", "I read in 2.7 - todays descrption and can;t understand it." Today's mechanism
again, in steps. The new design (§2.10) replaces it and does not need it.

1. The fact's term stays as the program wrote it: `holder(h: wrap(v: 1))`. A term has no place for
   a type.
2. So the type is kept beside the term. When the fact is stored, the knowledge base works out the
   fact's type, `Holder[E = Int64]`, and keeps the `Int64` in the clause's record, next to the
   term (`RuleEntry.fact_key`).
3. The tree is given both, the term and the type. It stores the fact on a path of three parts: the
   name, the type, the arguments.

   ```text
   holder → Int64  → h: wrap(v: 1)
   holder → Colour → h: wrap(v: red)
   ```

4. The goal's term has no place for a type either. The program wrote
   `Holder[E = Int64].holder(h: ?w)`. The load keeps the goal `holder(h: ?w)` and puts the type
   `Int64` next to it, in a wrapper around the goal
   (`__within_requirements(holder(h: ?w), holder, fact_type: …)`).
5. When the goal runs, the lookup is called with two things, the goal and the type
   (`query_view_keyed(goal, type)`). The tree walks `holder`, follows `Int64`, and matches the
   arguments. It never reaches the fact under `Colour` (`wi_dapcn_s34_facts_by_type_test`,
   `candidates_at_type`: 1, not 2).

So no extra parameter is added to the fact. The extra thing is the type, kept beside the fact's
term where it is stored, and passed beside the goal's term to the lookup.

Where the type step gets the type (the user: "Where type-step get information about type?"): from
outside the tree, both times. The tree knows nothing of types.

- For a stored fact, from the load. The load types every fact, and hands the tree the fact's term
  and its type.
- For a goal, from the goal's wrapper, which the load wrote. The load takes the goal's type from
  what the program wrote: the bracket, the type of an argument, or another goal of the clause.
- Inside a rule with a type parameter, from the `SortDomain` dictionary the caller passed, read
  when the goal runs.
- Where nothing gives the goal a type, the load refuses the goal (`anyH`).

Three more facts about today:

- Inside a rule with a type parameter, the type is not known at load. It is read, when the goal
  runs, from the `SortDomain` dictionary the caller passed.
- A fact whose type leaves a place open, `fact bag(items: [])`, is stored with a variable there,
  and answers at every type.
- A relation that has a rule among its clauses has no type on its path. A goal on it is matched
  against every head.

**6. So today there are two mechanisms.** For a rule, the type is kept beside the clause, and a test
in front of the body uses it. For a fact of a sort with a type parameter, the type is a step of the
tree's path. Decision 12 asks for one mechanism. §2.10 is that mechanism.

#### The alternatives weighed before decision 13 (superseded; kept as the record)

The user, 2026-12-20: "But its unclear, how discriminator tree will be changed", "i.e. discriminator
tree walks over terms", "where this index of constructor will be in term-like structure?", "Or we
should add to TermView types (Term, Value, NodeOccurence) index in head ?", "Or we would have terms
like select_constructor(i, original-head) ?"

**What the goal's term already says.** A constructed value's head is its constructor's name: `a` in
`a(n: 1)`, and `hr` for a nullary `hr`. The knowledge base maps a constructor to the one sort it
belongs to (`sort_of_constructor`, one lookup). A literal's kind is in the term: a string, an
integer, a big integer, a float, a boolean. Only an opaque value, such as a closure, a stream or a
map, has no head the tree can read (`ViewHead::Opaque`). Today such a value matches variable edges
only.

**Three ways.**

1. **A variable edge that carries a sort (recommended).** The column `?x: A` is stored as a variable
   edge marked `A`. The head stays as written. The column's type is handed to the tree beside it, as
   the type step's key is. At the edge, the tree reads the head of the goal's argument:
   - a constructor: the edge is taken if the constructor's sort is `A`;
   - a literal: taken if its kind is `A`;
   - an unbound variable: taken, as today; the clause's fill then gives `?x` values of `A`;
   - an opaque value: open. Its view would have to say its sort. That is the one place `TermView`
     would change, and only for a `Value`.
   The goal's term does not change. `Term` and `NodeOccurrence` need no new field: a constructor's
   name already says which constructor it is.
2. **One path per constructor.** `?x: A` is stored once for each constructor of `A`: `p(a(…), …)`,
   then `p(a2(…), …)`. The tree's keys stay as they are. But a path through `a(…)` does not bind
   `?x` to the whole argument, so the tree would need a pattern that matches a constructor and binds
   the whole subterm too. A literal type such as `Int64` has no list of values to file. A clause
   with two typed columns, of 3 and 4 constructors, is stored 12 times.
3. **A wrapper term, `select_constructor(i, …)` (the user's).** The stored head holds
   `p(select_constructor(A, ?x), …)`, and the goal's argument is read as
   `select_constructor(i, a(n: 1))`, so the tree's present keys match the two. But the head changes
   for every reader of it, not only the tree: unification, printing, the typer. The goal must be
   wrapped at exactly the typed columns, and those differ from clause to clause, so the walk would
   have to know the clause before it has found it. If instead every value carried its constructor's
   number, every term would change.

**For the choice at load (decision 10): an extra argument (the user's: "or have extra argument
at runtime").** The call passes, beside its arguments, the column types the load knows there. Each
clause is stored under its own column types, as a fact of a relation with type parameters is stored
under its type key today (`TypeStep`, 077 S3.4). The tree's present keys then tell `Int64` from
`String`. Where the load knows nothing at the call (`which`), the slot is an unbound variable. It
matches every clause's key, and the value's constructor must still choose (way 1 above). So the
extra argument gives decision 10, and way 1 gives decision 11.

The extra argument is needed where the load knows the type and the value is unbound when the call
runs. Measured today (`choice.anthill`):

```anthill
rule p(?x: Int64, ?y: String) :- ?y <=> "Int"
rule p(?x: String, ?y: String) :- ?y <=> "String"
rule viaN(?n: Int64, ?y) :- p(?n, ?y)
```

| query | answers today |
|---|---|
| `viaN(5, ?y)` | `"Int"` |
| `viaN(?n, ?y)` | two conditional answers: `"Int"`, and `"String"` with `?n` waiting to be an `Int64` and a `String`, which no value is |

With way 1 alone, an unbound `?n` still reaches both clauses, since it has no constructor yet. With
the type passed, the call opens the `Int64` clause alone (reasoned, not built).

**What none of them does.** At a sort with type parameters, the edge holds the sort: `List`, not
`List[T = Int64]`. A constructor tells the sort, not its parameters: `cons` builds a
`List[T = Int64]` and a `List[T = String]` alike, and `nil` is a value of both. Two clauses at
`List[T = Int64]` and `List[T = String]` are not told apart by a constructor. That is the next open
point.

### 2.8 One mechanism for facts and rules (decision 12; the rule below is proposed)

Today the two differ (§2.7). A fact of a relation with type parameters is stored with a type key,
and a goal over it passes the type the load fixes, or is refused (§8.13, `anyH`). A rule's clauses
are stored with no type: a typed column is a plain variable in the tree, and the test in front of
the body chooses.

One rule for every clause, fact or rule (proposed, not decided):

1. Every clause is stored with its column types, through the type step. A goal passes the types the
   load knows. A type the load does not know matches every clause. This is decision 10, and it is
   today's mechanism for facts, used for rules too.
2. The head is matched against the goal's value, as it is now. A value written in a head is matched
   by its constructors and literals. A typed variable in a head is matched by the value's sort (the
   sort edge, §2.7). This is decision 11.
3. Where neither the load nor the value's constructor tells two clauses apart, the load refuses the
   goal, as it refuses `anyH` today. Two clauses at `List[T = Int64]` and `List[T = String]`,
   called with a value whose type the load does not know, are refused: "write the type".

Point 3 answers the open point of §2.7 ("What none of them does") the way facts answer it today.

**The types in the terms, not beside them** (the user, 2026-12-20: "Ohh -- discriminator tree
reflect head tree", "We have representation of head as term", "(not hash-cinsed, but term in any
representation)"). The tree walks a head and a goal through `TermView`, whatever carries them
(`TermId`, `Value`, `NodeOccurrence`). What is not in the term is not in the tree. Today two types
are kept beside the term: a typed column's type (removed from the head at load and kept as the
clause's bound, `rule_type_bounds`), and a fact's type key (`insert_pattern_keyed`'s `key`, and
`query_view_keyed`'s for a goal). One mechanism puts both in the terms:

| term | the type in it |
|---|---|
| a fact's head, `holder[E = Int64](h: wrap(v: 1))` | its type arguments |
| a rule's head, `p(?x: Int64, ?y: String)` | its variables keep their types |
| a goal, `Holder[E = Int64].holder(h: ?w)` | its bracket's type arguments |
| a goal in `viaN`, `p(?n: Int64, ?y)` | the type the load gave `?n` (an occurrence carries it today, `inferred_type`) |
| a goal `p(5, ?y)` | the literal's kind |

The tree walks both terms as now, with one new case: a variable with a type. `TermView` reports a
variable's type, for every carrier: the user's earlier "add to TermView … index in head". The key
passed beside a term goes; the type step stays, as the walk of the term's type arguments.

The user: "If you add edge to tree, it means that you shpuld add place to head, to have pattern".
So the change starts in the head's term, and the tree's edge follows from it. Today a head's term
has no place for a variable's type: the load removes `: Int64`, and `ViewHead::Var(Var)` carries
none. The occurrence form has places for both types: a variable node's type (`inferred_type`, which
a goal's variables carry today) and an application's type arguments (`Expr::Apply`'s `type_args`).
The hash-consed `Term` has neither.

§2.9 takes this up again: the forms that keep the term as it is, and write the types as ordinary
arguments.


### 2.9 The typed head as an untyped term (the user's forms, measured by hand; decided: decision 13)

The user (2026-12-20):

> "I think proposed design - all are about changing terms."
>
> "Also exists variant - have term as it, and map typed term to untyped term.  Wander, why it not
> in comparison"
>
> "Two possible encoding - keep types in named arguments in form. Typed(pattern, Type-Hash))"
>
> "or encode Typing over term ,    TypedHead(origin, variant0key)"

Both places of §2.8 change the term. A list of types on the application needs a new `TermView`
call, and a new part in every carrier (`Term`, `Value`, `NodeOccurrence`). A type on the variable
needs the same. It also needs a variable that keeps its type when a clause is opened, and when two
variables are bound to each other.

The other family keeps the term and `TermView` as they are. The load knows the types. It writes the
typed head as an ordinary term, with the types as ordinary arguments. It writes a goal the same
way. The tree then matches two ordinary terms, as it does now.

**The forms.** The clause is `rule p(?x: Int64, ?y: String) :- ?y <=> "Int"`. `key(…)` is one
ordinary term with one place per column. Today's key of a fact, `__fact_type(…)` (§2.7), is such a
term. A path below leaves out the edges that count arguments.

The name (the user, later the same day): "key is a bad name.   argument=types we can say." From
"Proposed" on, this part is called the *argument types* and is written `types(…)`. The tables of
measured programs keep `key(…)`: the programs and their file names spell it so.

| form | the head as the tree reads it | its path in the tree |
|---|---|---|
| the types in named arguments (the user's first) | `p(?x, ?y, type_1: Int64, type_2: String)` | `p`, `?x`, `?y`, `Int64`, `String` |
| each typed argument wrapped (the user's second) | `p(Typed(?x, Int64), Typed(?y, String))` | `p`, `Typed`, `?x`, `Int64`, `Typed`, `?y`, `String` |
| the whole head wrapped (the user's third) | `TypedHead(p(?x, ?y), key(Int64, String))` | `TypedHead`, `p`, `?x`, `?y`, `key`, `Int64`, `String` |
| the key as the first argument | `p(key(Int64, String), ?x, ?y)` | `p`, `key`, `Int64`, `String`, `?x`, `?y` |

The load writes a goal in the same form, with the types it knows. A type it does not know is an
unbound variable. In the last form, the call `p(5, ?y)` in `q` becomes `p(key(Int64, ?), 5, ?y)`.

**Measured by hand** (`docs/measurements/060-rewrite/forms-of-head/`, `run.sh`, `today.txt`). Each
form is written by hand as an ordinary program. `tInt` and `tStr` are two constructors that stand
for the types `Int64` and `String`. No column is typed, so no check runs anywhere. Only the
ordinary match of a goal with a head chooses a clause. This is the last form (`key-first.anthill`);
the others write the same type in their own place.

```anthill
  rule p(tInt, ?x, ?y) :- ?y <=> "Int"
  rule p(tStr, ?x, ?y) :- ?y <=> "String"
  rule q(?y) :- p(tInt, 5, ?y)                    -- the load knows `5` is an Int64
  rule qs(?y) :- p(tStr, "a", ?y)
  rule viaN(?n, ?y) :- p(tInt, ?n, ?y)            -- the load knows `?n: Int64`; `?n` may be unbound
  fact seed(5)
  fact seed("a")
  rule which(?v, ?y) :- seed(?v), p(?t, ?v, ?y)   -- the load knows nothing: `?t` is unbound
  rule tyOf(?v, tInt) :- SortDomain[T = Int64].check(?v)
  rule tyOf(?v, tStr) :- SortDomain[T = String].check(?v)
  rule which2(?v, ?y) :- seed(?v), tyOf(?v, ?t), p(?t, ?v, ?y)
```

`control.anthill` has the same clauses with no type at all: `rule p(?x, ?y) :- ?y <=> "Int"` and
`rule p(?x, ?y) :- ?y <=> "String"`.

| query | no type (`control`) | named arguments | `Typed` per argument | `TypedHead` | key first |
|---|---|---|---|---|---|
| `q(?y)` | `"Int"` and `"String"` | `"Int"` | `"Int"` | `"Int"` | `"Int"` |
| `qs(?y)` | `"Int"` and `"String"` | `"String"` | `"String"` | `"String"` | `"String"` |
| `viaN(5, ?y)` | `"Int"` and `"String"` | `"Int"` | `"Int"` | `"Int"` | `"Int"` |
| `viaN(?n, ?y)` | 2 answers | 1 answer, `"Int"` | 1 answer, `"Int"` | 1 answer, `"Int"` | 1 answer, `"Int"` |
| `which(?v, ?y)` | 4 answers | 4 answers | 4 answers | 4 answers | 4 answers |
| `which2(?v, ?y)` | | | | | `(5, "Int")` and `("a", "String")` |

Three notes on the programs.

- The named form is written with every argument named, and the type as `ty(1)` and `ty(2)`
  (`named-arg.anthill`). Today's load reads `tx: tInt` in a head as a positional argument
  (`named-arg-name.anthill`), and a head that mixes positional and named arguments as all
  positional (`named-arg-mixed.anthill`: "expected a term a clause of `m.p` can match (3
  positional), got 2 positional + `tx`").
- A goal that writes no type argument is refused at load, by the rule on a goal's shape that
  exists (`named-arg-bare.anthill`: "expected a term a clause of `m.p` can match (0 positional +
  `x` + `y` + `tx`), got 0 positional + `x` + `y`").
- In `typed-head.anthill`, `p` is data (an entity), and the relation is `typedHead`.

**What every form does.**

1. Where the load knows the type, the ordinary match chooses the clause. There is one answer, with
   no check in front of a body and no change to the tree. The other clause's body does not run: it
   would add a second answer, as in `control`. `viaN(?n, ?y)` has one answer with no condition;
   today's typed program gives two conditional answers, one of them impossible (§2.6).
2. Where only the value decides (`which`), every form reaches both clauses. The goal's type place
   is an unbound variable, and it matches both keys. `which2` first runs a step that reads the type
   off the value, and its answers are right. So decision 11 needs one more step in every form:
   before the lookup, a type place the load left open is set from the value, when the value is
   bound. `5` gives `Int64`. `a(n: 1)` gives the sort of its constructor `a`. An unbound value
   leaves the place open, and the goal reaches every clause.

**How the forms differ.**

*The work of one lookup* (the user: "Why one key per head -- are you measured somethig >", "What
mean - measuring the cost of each form ?   What is cost of each form?"). The first measurement was
of answers only, and the answers are the same in every form. It gave no reason for one form over
another. What can differ is the work of a lookup: how many stored clauses the tree passes before it
reaches those that match. The tree walks a term's positional arguments in order, then its named
arguments by the number the symbol table gave each name when it first met it (`walk_named_keys`,
`sort_named_keys_for_matching`). That is neither the order an entity declares its fields in, nor
alphabetical order. At a goal's unbound argument, the walk follows every stored alternative at that
place (`query_arg_value`).

Measured (`forms-of-head/cost/`: `gen.py`, `time.sh`, `times.txt`; the release build of
2026-12-18). Each program has 2000 facts of one relation with two columns, an `Int64` and a
`String`. A type is a number here. A lookup gives the type and leaves both values unbound. A time
is for all the lookups of a query, in seconds: the query with the lookups, less the same loop with
none; the least of three runs. A difference under about 0.05 is noise.

| form, as a fact | 2000 types, 1 fact at each: 10 000 lookups | 50 types, 40 facts at each: 250 lookups | 2 types, 1000 facts at each: 10 lookups |
|---|---|---|---|
| key first, `h(key(k, k), a, b)` | 0.03 | 0.04 | 0.05 |
| the type in the name, `h1(a, b)` | 0.03 | 0.03 | 0.03 |
| a pair per argument, type first, `h((k, a), (k, b))` | 0.04 | 0.05 | 0.06 |
| `TypedHead(relation, key, origin)` | 0.05 | 0.03 | 0.02 |
| key first, the type a term three levels deep | 0.06 | 0.04 | 0.03 |
| a pair per argument, value first, `h((a, k), (b, k))` | 11.6 | 0.35 | 0.06 |
| `Typed` per argument, an entity `typed(v, ty)` | 11.7 | 0.37 | 0.07 |
| the same entity declared `typed(ty, v)` | 11.7 | 0.36 | 0.08 |
| the same entity with two field names nothing else uses, the type declared first, `typed(zqty, zqval)` | 0.07 | 0.06 | 0.06 |
| the same, the value declared first, `typed(zqval, zqty)` | 11.6 | 0.36 | 0.07 |
| named arguments, `h(a: …, b: …, ta: k, tb: k)` | 16.0 | 0.45 | 0.05 |
| `TypedHead(origin, key)` | 31.7 | 0.83 | 0.08 |

What it shows.

1. One thing decides the work: whether the tree meets the type before the values. Where it does, a
   lookup takes 3 to 6 microseconds. Where it meets an unbound value first, it passes every stored
   value: 1.2 to 3.2 milliseconds a lookup with 2000 types, about ten to twenty-five times the work
   with 50 types, and nothing that can be measured with 2.
2. One term of argument types per head and a type per argument cost the same, where both put the
   type first. The measurement does not choose between them.
3. A number and a name with the type in it cost the same. A term costs more as it gets deeper (the
   table after this list). The first reading here was "a term three levels deep costs the same as a
   number". It came from one size, and it holds for a small type only.
4. An entity's named fields are walked by the number the symbol table gave each field name, not in
   the order the entity declares them. With the names `v` and `ty`, both declared orders were slow.
   With two names nothing else uses, the declared order decided: the type first is as fast as a
   pair, the value first is slow. So the user's `Typed(…)` works as an entity too, where the type's
   field has the lower number. A pair has positional places and does not depend on that. The first
   reading here was "a wrapper whose order matters needs positional places"; it came from the one
   pair of names.
5. `TypedHead(origin, key)` reaches the key last. `TypedHead(relation, key, origin)` reaches it
   after the relation's name and before the values.

*The size of the type term.* The same data, with the type first, and each of the two types a term
`tl(tl(… tb(k)))` so many levels deep. 2000 types, 10 000 lookups, seconds:

| the type in the lookup | the type is bound when the call runs | the type is a constant of the rule |
|---|---|---|
| a number | 0.02 | 0.03 |
| a term 3 levels deep | 0.06 | |
| a term 30 levels deep | 0.33 | 0.28 |
| a term 100 levels deep | 1.14 | 0.87 |

The time grows with the depth: about 0.4 microseconds for each level of a type, in each lookup,
where the type is a constant; about 0.5 where the call builds it. A lookup with a number is 2 to 3
microseconds. Reckoned from that slope, and not measured with real types: a head with two columns
at types of five levels each takes about twice the time of a lookup with a number.

Each lookup here walks the type twice: once to build the goal's `GoalKey`, which the resolver does
at every lookup, and once in the tree. The 0.4 microseconds is the two together. They are not
measured apart.

The user: "12 seconds ?   We have linear searh in discriminator tree?" In this one case, yes. 12
seconds is 10 000 lookups, so one lookup is 1.2 milliseconds: the walk passes the 2000 stored
values, because the goal leaves the value unbound and the tree reaches the value before the type.
It is how the tree works for any relation, with no type involved. A plain relation of two columns,
2000 facts, 10 000 lookups that give one column and leave the other unbound:

| the column the goal gives | seconds |
|---|---|
| the first, `h(k, ?a)` over `fact h(k, i)` | 0.03 |
| the second, `h(?a, k)` over `fact h(i, k)` | 3.6 |

The tree is an index in one order of the arguments. A goal that gives only a later argument passes
every stored value of the earlier ones (§4, second item).

*What else reads the head*, if the KB stores the head in the form:

| form | what a reader of a stored head meets |
|---|---|
| named arguments | the top symbol and the written arguments as before, and named arguments it must skip |
| `Typed` per argument | each typed argument is a `Typed(…)` term, not the pattern the program wrote |
| `TypedHead` | the top symbol is `TypedHead`, not `p`. About 225 lines in 30 or more files mention `rules_by_functor`, the lookup of a relation's clauses by the head's top symbol |
| key first | every written argument is one place later |

The parser already makes the second form: it lowers `?x: T` to the term
`typed_var(?x, type: T)`. The load removes it and keeps the type beside the head, "so the
discrimination tree indexes a typed head identically to the untyped one" (`parse/convert.rs`).

**Today is the third form, with the pair kept apart.**

- A goal that carries a type is a wrapper term already. The load replaces the goal in the rule's
  body by `__within_requirements(goal, relation, dictionaries…, fact_type: key)`
  (`typing/rule_goal_routes.rs`, `write_fact_type`). `rule outer(?a, ?b, ?c) :- cmp(?a, ?b, ?c)`
  is stored with the goal `__within_requirements(cmp(?a, ?b, ?c), cmp, ?f)`.
- When the goal runs, the resolver takes the wrapper apart (`within_requirements_inner`,
  `within_fact_type`). It gives the tree the goal and the key as two things
  (`query_view_keyed(goal, key)`).
- A head is not a wrapper. The KB keeps the head as written, and its key beside it
  (`RuleEntry.fact_key`). A typed column's type is beside it too (`RuleEntry.type_bounds`).
- The tree has a step of its own for the two keys: an edge that is no part of a term
  (`DiscrimKey::TypeStep`), and a second walk that compares keys (`GoalTypeKey`, `key_ends`).
- A goal meets a head only in the tree. The head is never opened as a term; the match is what the
  tree returns (`rustland/CLAUDE.md`, "De Bruijn Variables").

**Proposed, second version** (superseded by the user's form below, decision 13). The user: "Why pairs ?   Having something like
anthill.kernel.TypedHead. is more maintanible."

The first version kept the head and its argument types as two things, and gave the tree a term that
is stored nowhere. The objection holds. A term nobody can print is hard to maintain, and a goal's
type already rides in a real term with a kernel name (above).

1. A typed head is one real term, `anthill.kernel.TypedHead(relation, argument types, origin)`. For
   `rule p(?x: Int64, ?y: String) :- …` it is `TypedHead(p, types(Int64, String), p(?x, ?y))`:
   - the relation is the rule's name, `p`; all the clauses whose head is `p(…)` are one relation;
   - the argument types are one ordinary term with one place per column, `types(Int64, String)`; a
     column with no type has an unbound variable there;
   - the origin is the head as the program wrote it, without the types, `p(?x, ?y)`.
2. The order is the measured one: relation, argument types, origin.
3. A goal over such a relation is asked of the tree as the same term. `p(5, ?y)` is asked as
   `TypedHead(p, types(Int64, ?), p(5, ?y))`. Its marker holds the three parts today: the goal, the
   relation, the key.
4. The tree matches the two as it matches any terms. Whether the argument types are compared in one
   step is the next question below.
5. Decision 11: where the load left a place of the goal's argument types open, and the argument is
   bound when the call runs, the resolver sets the place from the value before the lookup.
6. Facts and rules alike (decision 12). A relation is stored this way when a clause of it has a
   typed column, or its facts have a type parameter. Every clause of it then has the form; a clause
   with no type has argument types of unbound variables.

What it costs: a reader of a stored head must read the origin. Counted 2026-12-20 in
`anthill-core/src`: 88 calls of `rule_head_value`, 18 of `rule_head`, and about 72 direct reads of
the field. The two accessors can answer the origin; the direct reads move to them. An index by the
head's top symbol (`rules_by_functor`) takes the origin's.

What it saves: the key kept beside the head (`RuleEntry.fact_key`), and the tree's own step for
keys (`DiscrimKey::TypeStep`, `GoalTypeKey`, `key_ends`).

**The user's form: decided** (decision 13, 2026-12-20; asked to record it, the user: "Yes, record it").
The user: "Now: `TypeHead(realtion, argument_types, argument-names)` What you think ?"

Read here as `anthill.kernel.TypedHead(relation, argument types, arguments)`:

```text
TypedHead(p, types(Int64, String), args(?x, ?y))      -- rule p(?x: Int64, ?y: String) :- …
TypedHead(vals, types(List[T = Int64]), args([1]))    -- fact vals([1])
TypedHead(p, types(Int64, ?), args(5, ?y))            -- the goal p(5, ?y)
```

The third part is read as the head's arguments as the program wrote them. For `?x: Int64` that is
the name `?x`. A fact has a value there (`[1]`), and a rule may write a pattern. The user confirmed
this reading of "argument-names" with the decision.

Against the second version, `TypedHead(p, types(…), p(?x, ?y))`:

- The relation's name is written once. The second version wrote it twice, and such a term can say
  `p` in one place and `q` in the other.
- The order is the same: name, types, arguments. Its cost is measured: the program `typed-head-rel-
  first` of the timing has this shape, a name, then the types, then the arguments under a symbol of
  their own (`th(relH, key(k, k), hrow(a, b))`): 0.05, 0.03 and 0.02 seconds in the table above.
- Measured by hand (`forms-of-head/typed-head-args.anthill`, `today.txt`), with today's tree and no
  check: `q(?y)` answers `"Int"`, `qs(?y)` answers `"String"`, `viaN(5, ?y)` answers `"Int"`,
  `viaN(?n, ?y)` has one answer, and `which(?v, ?y)` has four. These are the answers of every other
  form.
- The head as the program wrote it, `p(?x, ?y)`, is stored nowhere. A reader takes the name from
  the first part and the arguments from the third. A rough scan of the 103 calls of `rule_head` and
  `rule_head_value` in `anthill-core/src` (keywords in the four lines from each call, not a reading
  of each): 34 read the name only, 7 the name and the arguments, 4 the arguments only, and 58 pass
  the head on whole or could not be told.

To settle when built: the types and the arguments have the same places (the same count, the same
labels). The load builds both from one head, so they agree; the term itself does not force it.

**How a goal's argument types meet a clause's** (the user: "What will be the choice to selection?
Calculating subtype relation in runtime?", "I'm afraid this will be expensive", "Ok.   But if
compares by equality,  than ? can match any or only ?", "(assumed subtyping is resolved during
compillation)").

- The tree matches two terms of argument types as it matches any two terms. Two names or two
  literals match only when they are the same. An unbound variable on either side matches any term.
  `which` shows it: its type place is unbound, and it reaches both clauses.
- No subtype relation is computed when a call runs. The load uses it once, where it types the call:
  it finds the clauses whose column types take the argument, and writes the clause's own type in
  the goal. An example of the rule (not a measured program): `rule takeAny(?c: Colour) :- …`,
  called with an argument the load knows is a `Colour.red`. The load knows a `Colour.red` is a
  `Colour` (§8.2), and writes `Colour`. When the call runs, `Colour` meets `Colour`.
- Where the load cannot choose and the value is bound when the call runs, the place is set from the
  value's constructor: one read of a table (`sort_of_constructor`), then the same match.
- Where neither decides, the load refuses the call and asks for the type, as it does today for a
  goal over facts that leaves its type open (§8.13).

**One step for the argument types: a hash, a mangled name, a term's id** (the user: "Why you think
that hash cab;t stand for a type with unknown type?", "About key/hash -- you mean - than unground
types can admin many ground types. Agree - for unground types.", "But in our cases most types are
ground.", "We can also mangle name,  as Java or C++ does", "But I disagree ---  I think that we can
have O(1) hash for tyopes i unground form and strange that we don't use it", "so, we can how
different patches for ground and unground types", "I can't  understand -- maybe we understanding
hash-point differently").

The last quote says the two readings may differ. The user then put the point so: "I.e.  - I think
now any term have hash (btw,  is in TermView ?). wich is Hash for Term and HashKey for Value, whoch
should choose same path (and be cogerent) with Term Hashing." And, shown the list below: "I think I
have mean GoalKey", "It is calculated for each goal,  because we tabulate results during search".
So the hash the user means is `GoalKey`, and both of the user's statements about it hold (the last
two entries of the list).

*What hashing exists today* (read in the code, 2026-12-20; no type is named `HashKey`).

- A stored term has one id. The term store interns every `Term` (`TermStore.hash_index:
  HashMap<Term, TermId>`), so two equal stored terms are one `TermId`, and two ids are compared in
  one step. A term with variables is interned like any other.
- A `Value` has no hash of its own (`Value` derives `Clone` and `Debug` only).
- One structural key is read through `TermView`, for every carrier: `goal_fingerprint(view)` gives
  a `GoalKey`, a list of tokens, one for each node. A `Term`, a `Value` and a `Node` of the same
  structure give the same key, which is the coherence the user describes. It keys the resolver's
  answer sets, the query cache and the host `Map`. It is a function over `TermView`, not a call of
  the trait. Each call walks the whole term: it is not one stored number.
- The resolver builds a goal's `GoalKey` at every lookup of candidate clauses, before it asks the
  tree (`rule_candidates_at`: `goal_fingerprint(kb, goal_val, …)`). With the goal's type key it is
  the key of a table kept for one query, from a goal to the clauses the tree returned for it
  (`query_cache: HashMap<(GoalKey, Option<TermId>), …>`). A goal with an unbound variable is not
  stored in the table (`is_cacheable`); its key is built all the same.
- The discrimination tree uses neither the id nor the `GoalKey`. It walks the term.

What follows is the measured part, and then one reading of the hash point, to be confirmed with the
user.

*Two things written here before were wrong.*

1. "None of them can stand for a type that is not ground." Too broad. A type with a variable in it
   has one number too. The term store gives every stored term one id, and a term with variables is
   a stored term. A fact's type is kept as such an id today (`RuleEntry.fact_key`), with its
   variables numbered in the order they first stand: "one term for one type"
   (`canonical_fact_key`). Two types that differ only in the names of their variables are one term,
   one id.
2. "A term costs the same as a number." Only for a small type (the table of sizes above). The tree
   does not compare the two ids. It walks the type's term, 0.4 microseconds a level.

*What one number answers.* Whether two types are the same. It does not answer whether a clause at
one type takes a goal at another. Measured (`forms-of-head/open-type.anthill`, `today.txt`):

```anthill
  fact vals([1])        -- a list of Int64
  fact vals(["a"])      -- a list of String
  fact vals([])         -- a list of anything: List[T = ?]
  rule ints(?l: List[T = Int64]) :- vals(?l)
```

`ints(?l)` answers `[1]` and `[]`. The goal is at `List[T = Int64]`. One of its two facts is at
`List[T = Int64]`, the same type, the same number. The other is at `List[T = ?]`: another type,
another number, and the goal must reach it.

*The reading now.* The user, shown it: "List[Int] - 1-st patch,   List - 2-nd." So the two places
are as below: a clause at `List[T = Int64]` in the first, a clause at `List[T = ?]` in the second.
And: "From other part,  maybe hash-based optimization leave as separate question." So the hash is
not part of the decision on the form. It is kept here as a separate question (§5).

1. The goal's `GoalKey` is built at every lookup already. A `GoalKey` is the term's tokens in
   order, so the argument types are one run of the goal's tokens. Finding a clause by that run adds
   no walk of the type.
2. The head keeps the real `types(…)` term, so that it can be printed. The key is how the tree
   stores and finds it.
3. A clause whose argument types are ground is stored under the key of its `types(…)` term. A goal
   finds it by one read of a hash table, whatever the size of the type.
4. A clause whose argument types have a variable (`vals([])`) is on a second path: its key is
   matched token by token, and a variable takes one whole term of the other side. Today's type step
   matches a goal's key against the stored keys in this way (`GoalTypeKey`, `key_ends`,
   `skip_one_term`).
5. A goal with ground argument types looks in both places at every lookup, and its candidates are
   those of the two together. It is not "the second where the first finds nothing" (the user asked:
   "i.e. at first it check by hash,  if not found - by argument types?"). In `open-type`, `ints(?l)`
   must answer `[1]`, which the key finds, and `[]`, which is in the second place. Where no clause
   of the relation has a variable in its argument types, the second place is empty, and the lookup
   is the one read.
6. A goal with a variable in its argument types is matched token by token against each stored key
   of the relation. Where the whole place is one unbound variable, it reaches all of them with no
   test.

Mangling fits the choice at load (decision 10). Java and C++ choose an overload when they compile,
with subtyping resolved then, and the name carries the choice. Two things it lacks here:

- a goal that only the value decides (decision 11) has no name at load;
- one relation becomes several names, so a reader that asks for the clauses of `p` must ask for
  each of them (about 225 lines in 30 or more files mention `rules_by_functor`).

**One term of argument types per head, or a type per argument.** The measurement does not choose:
both cost the same with the type first. What is left:

- a type per argument needs the type walked before the value in each wrapper: a pair does it by
  position; an entity does it only where the type's field name has the lower number (measured
  above);
- every argument of every clause and goal of the relation is wrapped, typed or not, so that the two
  shapes agree;
- a goal cannot wrap a place inside its own value, so a type inside a pattern
  (`pair(?a: Int64, ?b)`) must be moved into the column's type in both;
- one number for the argument types of a whole head is one step; a type per argument is one step
  for each argument;
- both sides have one key per head today: a fact's `__fact_type(…)`, and a goal's `fact_type:`
  entry.

These are reasons of less code, not of cost.

**A fast test that a value belongs to a type** (the user: "Interesting question,  can we invent
fast 'type-belonging' algorithms", "btw,  how many types in stdlib?"). A note; not designed.

The standard library, loaded, has 229 sorts (measured 2026-12-20: one `SortInfo` row for each, by
`SortInfo(name: ?n, kind: ?k, parameters: ?p)` on the release build): 105 declared with `sort`, 81
with `entity`, 36 with `enum`, and 7 built in with no declaration. 67 of them take type parameters.
They have 283 constructors in all.

Two questions are in it.

- *Does the value's constructor belong to the type?* This can be one step. The run-times of object
  languages do it: when the program is compiled, every class gets a table, or a range of numbers,
  of the classes it is a subtype of (Cohen's display; interval numbering; bit-vector encodings),
  and the test when the program runs is one read or one compare. Here the same can be put in the
  tree: the load stores a clause under each sort whose values belong to the clause's column type
  (`Colour` for a column at `Colour.red`; `List` for a column at `Stream`, because
  `List provides Stream`). The value's sort then finds the clause by the ordinary match. A later
  load that adds such a sort stores the clause under it too.
- *Do the value's parts belong to the type's arguments?* Is every element of `[1, 2]` an `Int64`?
  This cannot be one step unless a value carries its type arguments, and here it does not: a goal
  "reads no type off a value" (the load's message for §8.13). That walk is what a written check is
  (decision 1).

**Open after this.** The form is decided (decision 13). What is open is listed in §2.10, point 9,
and in §5.


### 2.10 The new design in one place (decision 13; what is proposed is marked)

The user, on the description above (2026-12-20): "untyped columns still not described.", "How
untyped calles can become typed before call - not described", "hmm,  in discriminator I miss arity
?  or it checked automatically?", "About fact type -- I stll can't understand, we pass extra
parameter to fact ?", "The descriptio is unclear", "I can't understand", "We need to design new."

This section describes the new design on its own. It does not use how types are kept today.

**Changed by decision 17.** Points 4a and 7 are withdrawn. A goal's argument types are always
written at load: a type, or `?` where the load knows none. A bound value with no type does not
reach a typed column: the clause is a load error. So in point 4's table the third line is a load
error where `p` is a typed rule, and in point 8's table `which` and `whichT` show what the
withdrawn ways did. **Changed by decision 18:** in point 3, a fact with no declared type has `?`
at each place of `types(…)`, and only a fact of an entity has types there. The new text of 060,
`060-draft.md`, has the design as it stands.

**1. Every stored clause is one term with three parts** (decision 13).

```text
TypedHead(relation, types(…), args(…))
```

- The relation is the name of the rule or of the fact.
- `types(…)` has one place for each argument. The place holds that argument's type.
- `args(…)` has the arguments as the program wrote them.

Nothing is kept beside this term, and nothing is passed beside it.

**2. A rule.**

| the program | the stored head |
|---|---|
| `rule p(?x: Int64, ?y: String) :- …` | `TypedHead(p, types(Int64, String), args(?x, ?y))` |
| `rule u(?x, ?y: String) :- …` | `TypedHead(u, types(?, String), args(?x, ?y))` |
| `rule r(?a, ?b) :- …` | `TypedHead(r, types(?, ?), args(?a, ?b))` |

A column with no written type has an unbound variable at its place in `types(…)`. Such a column
has no type (decision 8). It matches a goal at any type, and nothing is tested there. The last line
is decision 15: a rule with no typed column has the same form.

**3. A fact** (decision 14). A fact's arguments are values. The load knows a value's type, and
writes it.

| the program | the stored head |
|---|---|
| `fact seed(5)` | `TypedHead(seed, types(Int64), args(5))` |
| `fact vals([1])` | `TypedHead(vals, types(List[T = Int64]), args([1]))` |
| `fact vals([])` | `TypedHead(vals, types(List[T = ?]), args([]))` |

So no extra parameter is passed to a fact. The fact's type is the second part of its own term.

**4. A goal** is asked of the tree as the same term. Its `types(…)` holds what the load knows about
each argument at that call. Where the load knows nothing, the place is an unbound variable.

| the goal in the program | what the load knows | the term asked of the tree |
|---|---|---|
| `p(5, ?y)` | `5` is an `Int64` | `TypedHead(p, types(Int64, ?), args(5, ?y))` |
| `p(?n, ?y)` in `rule viaN(?n: Int64, ?y) :- p(?n, ?y)` | `?n` is an `Int64`: the head says so | `TypedHead(p, types(Int64, ?), args(?n, ?y))` |
| `p(?v, ?y)` after `seed(?v)` | nothing | `TypedHead(p, types(?, ?), args(?v, ?y))` |
| `p(?v, ?y)` after `seed(?v), SortDomain[T = Int64].check(?v)` | `?v` is an `Int64`: the check says so | `TypedHead(p, types(Int64, ?), args(?v, ?y))` |

**4a. One type for one variable of a clause** (decision 16, withdrawn by decision 17). Where the load knows no type for a
variable, the variable still has one place for its type: one unbound variable, written in every
goal of the clause that uses it.

```anthill
fact seed(5)                                  -- TypedHead(seed, types(Int64), args(5))
fact seed("a")                                -- TypedHead(seed, types(String), args("a"))
rule which(?v, ?y) :- seed(?v), p(?v, ?y)
```

```text
the first goal:   TypedHead(seed, types(?T), args(?v))
the second goal:  TypedHead(p, types(?T, ?), args(?v, ?y))        -- the same ?T
```

The first goal matches the fact `seed(5)`, and the match binds `?T` to `Int64`. The second goal is
then asked at `Int64` and finds that clause alone. Nothing is read off the value: the fact's own
type passes to the next goal through the variable. Measured by hand (`whichT` in
`typed-head-args.anthill`): `(5, "Int")` and `("a", "String")`, where `which`, with two separate
variables, gives four answers.

By decision 8, an untyped rule's column has a variable of its own in the rule head, so a type does
not pass through such a rule.

**5. How a value with no type gets one before a call** (the rule of §2.2; decision 7). The load
knows the type of an argument when one of these holds:

- the argument is a literal or a constructor written in the call: `5`;
- it is a head column of the calling rule with a written type: `?n: Int64`;
- an earlier goal of the body gave it one: a typed column of a typed rule, or an operation's result;
- a written check stands before the call: `SortDomain[T = Int64].check(?v)`.

A value that comes out of an untyped rule's column has no type (decision 8). The last line of the
table in point 4 is how it gets one: the program writes the check, and the load then writes the
type in the goal.

**6. What the match does.** The tree matches the goal's term with each stored head, as it matches
any two terms:

- two names, or two literals, match when they are the same;
- an unbound variable on either side matches anything;
- the number of arguments is checked without anything written for it: for each term with
  arguments, the tree stores the count of its arguments right after its name. So `args(?x, ?y)`
  and `args(?x, ?y, ?z)` are on two paths.

| the goal's place | the clause's place | the result |
|---|---|---|
| `Int64` | `Int64` | they match |
| `Int64` | `String` | they do not match; the clause is not opened |
| `Int64` | `?`, a column with no type | they match; nothing is tested |
| `?`, the load knows nothing | `Int64` | they match as terms; point 7 says what else happens |

**7. A goal that knows no type, at a typed column** (decision 11, withdrawn by decision 17 but for the unbound case).

- The value is bound when the call runs. Before the lookup, the place is set from the value's
  constructor: `5` gives `Int64`, `a(n: 1)` gives `A`. The match is then as in point 6. With point
  4a this step is needed only for a value that no fact and no typed position gave a type.
- The value is unbound when the call runs. The goal reaches every clause, and each clause's fill
  gives the value the values of its own type.
- The constructor does not tell the whole type: `[1]` is a list, but its constructor does not say
  of what. Open (§5): proposed, the load refuses the call and asks for a written check.

**8. Measured by hand** (`forms-of-head/typed-head-args.anthill`, `today.txt`; today's tree; the
program writes the three-part terms itself, with `tInt` and `tStr` standing for the two types):

| the query | what it shows | answers |
|---|---|---|
| `q(?y)` | a goal at `Int64`, two clauses at `Int64` and `String` | `"Int"` |
| `qs(?y)` | a goal at `String` | `"String"` |
| `viaN(?n, ?y)` | the type is known and the value is unbound | one answer, `"Int"` |
| `which(?v, ?y)` | the goal knows no type, and nothing sets the place from the value | 4 answers, two of them wrong: point 7's first step is needed |
| `checkedInt(?v, ?y)` | a written check before the call, then the goal at `Int64` | `(5, "Int")` |
| `checkedStr(?v, ?y)` | the same at `String` | `("a", "String")` |
| `uInt(?y)`, `uStr(?y)` | a clause with a column of no type, called at `Int64` and at `String` | `"any"` each |
| `uOpen(?v, ?y)` | the same, called with no type | `(5, "any")` and `("a", "any")` |
| `mInt(?y)` | one rule with a clause at `Int64` and a clause with no type, called at `Int64` | `"Int"` and `"any"` |
| `mStr(?y)` | the same rule called at `String` | `"any"` |
| `whichT(?v, ?y)` | `which` with one type variable for `?v` in both goals (point 4a) | `(5, "Int")` and `("a", "String")` |

**9. Open.**

1. Decided by decision 17: no value's constructor is read, and no fact passes its type on.
2. Gone with it: two clauses at types that share a constructor. The load knows the argument's
   type, or refuses the call.
3. A clause at a sort that other sorts refine, or at a sort with no constructors (`Stream`): how a
   goal whose type the load knows reaches it.
4. The hash as an optimization (a separate question, decision 13).
5. The spellings `types(…)` and `args(…)` stand in for names not chosen yet.


### 2.11 Where a goal gets the type of a value that came from a fact (decision 16, withdrawn by decision 17; the full question, kept as the record)

The user, 2026-12-20, on the question "Should the type a fact holds be passed on to the next goals
of the same clause?": "ABOUT WHAT IT IS ?!!!", "It was without context", "I can't answer on
questions without context", "Please,  give me -- where to read full version", "PLEASE,  GIVE ME
CONTEXT BEFORE ASKING QUESTIOB". And on the answer given: "i not sure, that I replies ciorrectly".
This section is the full version.

**1. What the load does for a variable.** The user: "I.e. loader try to infer type of a variable.
Is it not the same as during typing operation body ?  Is it described in 068 proposal?"

Yes, it is the same typing. Kernel-language §5.3: "What a rule variable's type is at load is read
off the whole clause, as an operation body's variables are: one typing over the clause's variables,
in any order of its goals, from every position that declares a type." Proposal 068 §3 says it for
an operation call written in a rule body: it is "typed by the operation-body typer … in an
environment carrying the rule's variable types".

So where the typing finds a variable's type, the load writes that type in the goal:

```anthill
rule viaN(?n: Int64, ?y) :- p(?n, ?y)
```

The rule head says `?n` is an `Int64`. The goal `p(?n, ?y)` is asked at `Int64`. Nothing is open
here. The question is not about this case.

**2. The case the typing cannot decide.**

```anthill
fact seed(5)
fact seed("a")
rule p(?x: Int64, ?y: String) :- ?y <=> "Int"
rule p(?x: String, ?y: String) :- ?y <=> "String"
rule which(?v, ?y) :- seed(?v), p(?v, ?y)
```

What is the type of `?v` in `which`? The typing at load cannot say. `seed` has a fact with an
`Int64` and a fact with a `String`. So `?v` is an `Int64` in one answer and a `String` in the
other. Which one it is, is known only when the program runs: when the goal `seed(?v)` finds a fact.

The right answers of `which(?v, ?y)` are `(5, "Int")` and `("a", "String")`. So when the program
runs, the second goal, `p(?v, ?y)`, must find the clause of `p` at the right type. The question is
where the second goal gets that type.

**3. The two ways.** By decision 14 each fact holds the type of its value: `fact seed(5)` is
stored as `TypedHead(seed, types(Int64), args(5))`.

*Way 1, pass it on.* For the first answer:

1. The goal `seed(?v)` finds the fact `seed(5)`. The fact holds `Int64`.
2. That `Int64` is kept as the type of `?v` for the rest of the clause.
3. The goal `p(?v, ?y)` is asked at `Int64`. It finds the first clause of `p` alone: `"Int"`.

*Way 2, read the value.* For the first answer:

1. The goal `seed(?v)` finds the fact `seed(5)`. The fact's type is not kept.
2. The goal `p(?v, ?y)` has the value `5` and no type. It looks at the value: `5` is an `Int64`
   literal.
3. It is asked at `Int64`. It finds the first clause of `p` alone: `"Int"`.

Here both ways answer `(5, "Int")` and `("a", "String")`. Each was run by hand, with the three-part
terms written out in the program: way 1 is `whichT` in `forms-of-head/typed-head-args.anthill`, way
2 is `which2` in `forms-of-head/key-first.anthill`.

**4. Where the two ways differ.** Over a list:

```anthill
fact anyL("i", [1, 2])
fact anyL("s", ["a"])
rule isInts(?l: List[T = Int64]) :- true
rule atI(?t) :- anyL(?t, ?l), isInts(?l)
```

The first fact holds `List[Int64]` for `?l`. The second holds `List[String]`.

| | way 1, pass it on | way 2, read the value |
|---|---|---|
| what the goal `isInts(?l)` has | the type the fact holds: `List[Int64]`, then `List[String]` | the value: `[1, 2]`, then `["a"]` |
| how it decides | `List[Int64]` matches the clause of `isInts`, and `List[String]` does not | the constructor of each value says "a list", and does not say of what; to know, every element must be looked at |
| what the program must write | nothing more | a check before the call: `SortDomain[T = List[T = Int64]].check(?l)` |
| `atI(?t)` | `"i"` | refused at load until the check is written, then `"i"` |

This table is reasoned. Nothing of it is built or run.

**5. How way 1 is done.** The first wording of the question was "Should a variable of a clause have
one type variable, shared by all its goals?" It meant this. The load does not know the type of
`?v`, so it writes one unknown for it, `?T`, and the same `?T` in both goals:

```text
the first goal:   TypedHead(seed, types(?T), args(?v))
the second goal:  TypedHead(p, types(?T, ?), args(?v, ?y))
```

Finding the fact `seed(5)` binds `?T` to `Int64`. The second goal then has `Int64` in it.

**6. The answer.** The user: "Yes, pass it on" (way 1); then, not sure of it, the question of
§2.12; then way 3 of §2.12 (decision 17). Ways 1 and 2 are both withdrawn.


### 2.12 Is an untyped rule typed? (the user's question, 2026-12-20; decided: way 3, decision 17)

The user, after reading §2.11: "We want rule be typed at compile-time,  but with this configuration
it is impossible,  because valuea are knonw at run0time.", "but fact are untyped.   And rule is
untyped.   So,  question - are we type untyped rules?"

**1. What is decided about an untyped rule.**

- The load types the body of every rule as it types an operation's body (kernel-language §5.3,
  quoted in §2.11). A goal's typed column, an operation's parameter and a constructor's field each
  give a type to the variable written there. So a wrong call in an untyped rule's body is a load
  error too.
- An untyped rule's own columns have no type (decision 8). Nothing is inferred for them. A value
  that comes out of one has no type.
- A value with no type does not reach a typed column. The load refuses the clause, and the program
  writes a check or a type (decisions 6 and 7).
- 060 as it is today states the aim: "after the typing pass, run time performs no typing
  operations".

So the answer is no. An untyped rule gets no types for its columns, and everything about types is
decided at load.

**2. What does not fit.** Decisions 16 and 11 each give `?v` a type while the program runs, in an
untyped rule, from facts with no declared type:

- decision 16 takes it from the fact the goal found;
- decision 11 takes it from the value's constructor.

Both are typing at run time. §2.11 showed these two ways and left out a third: the load refuses
`which`. The third way is what decisions 6, 7 and 8 already say. It is also what the user decided
on 2026-12-19 for the same case at a type parameter. `rule go2(?t) :- vals(?t, ?x),
Wrap[T = A].el(?x)`, with `vals` holding an `Int64` and a `String`, is refused at load: "nothing
the clause writes proves `?x` has type `A`". The user then: "i.e. we have no proof that x:A",
"Refuse go2 too". This is built.

**3. The three ways, on one program.**

```anthill
fact seed(5)
fact seed("a")
rule p(?x: Int64, ?y: String) :- ?y <=> "Int"
rule p(?x: String, ?y: String) :- ?y <=> "String"
rule which(?v, ?y) :- seed(?v), p(?v, ?y)
```

| | way 1, pass it on (decision 16) | way 2, read the value (decision 11) | way 3, refuse at load |
|---|---|---|---|
| `which`, as written | loads | loads | refused at load: nothing proves the type of `?v` |
| when the clause of `p` is chosen | when the program runs | when the program runs | at load |
| what is done about types when the program runs | the type the fact holds is matched at each goal | the value is looked at before each lookup | nothing; only the checks the program wrote run |

Under way 3 the program writes what it means, one clause for each type:

```anthill
rule which(?v, ?y) :- seed(?v), SortDomain[T = Int64].check(?v), p(?v, ?y)
rule which(?v, ?y) :- seed(?v), SortDomain[T = String].check(?v), p(?v, ?y)
```

In the first clause the check proves that `?v` is an `Int64`. So the load knows the type, and it
chooses the first clause of `p` at load. The second clause is the same at `String`.
`which(?v, ?y)` answers `(5, "Int")` and `("a", "String")`. Run by hand in the three-part form:
`checkedInt` and `checkedStr` in `forms-of-head/typed-head-args.anthill`.

Under way 3 there is a second way to write it: a typed rule over the untyped facts. Its fill tests
each value after its body (reasoned, not run):

```anthill
rule seedInt(?v: Int64) :- seed(?v)
rule whichInt(?v, ?y) :- seedInt(?v), p(?v, ?y)
```

**4. What way 3 costs.**

- The program writes more: a clause, or a typed rule, for each type.
- A rule over values of many sorts names them all. The test
  `a_typed_head_may_join_the_predicate_its_carrier_exposes` has this shape:
  `rule which(?v, ?tag) :- seed(?v), Spec.p(?v, ?tag)` over `fact seed(a(n: 1))` and
  `fact seed(b(n: 2))`. It loads today and gives two answers. Under way 3 it is refused until it
  writes a clause for `A` and a clause for `B`.
- How many programs are refused is not counted.

**5. What way 3 keeps, and what it withdraws.**

- Withdrawn: decision 16 (pass it on) and decision 11 (read the constructor).
- Kept: decisions 13 and 15, the three-part rule head. A goal's argument types are then always
  written at load: a type, or `?` where the load knows none.
- Kept: decision 14, as typing at load. A fact's value is a literal, and the load knows a
  literal's type. A goal whose type the load knows finds the facts at that type (`ints` in
  `060-draft.md` §5). A goal with no type gets no type out of a fact. To look at again, if a fact
  with no declared type should hold no type at all.

**6. Decided: way 3** (decision 17). It is the only one of the three in which everything about
types is decided at load. The user, while this section was being written: "We shoukd type,  because
p is typed. But this would be refused by rule,  that we can't pass untyped variable to typed rule.
If we want infer type,  we can't do it because we have two variant for p(?v,?y)", and: "So, this
will be compile-time error,  can't infer type for ?v for call p(?v,?y) when calling typed rule".

Two cases, one refusal. Where the callee has clauses at two types, as `p` has, the load cannot
find a type for `?v` at all: the user's words. Where the callee has one type, as `rule isInt(?x:
Int64) :- true` has, the column says what `?v` must be, and nothing proves that the value from
`seed` is one: decision 7, and `go2`. Both are load errors, and both are answered by a written
check.


### 2.13 Is a fact with no declared type a typed source? (decided: no, way A, decision 18)

**1. Where the question comes from.** By decision 17, `which` is a load error because the load
cannot find the type of `?v`: `p` has a clause at `Int64` and a clause at `String`. The user: "If we
want infer type,  we can't do it because we have two variant for p(?v,?y)". So what if the typed
rule has one variant? Then the load can infer the type. The user also said: "but fact are untyped".
This section is that case.

**2. The program** (`docs/measurements/060-rewrite/barefact.anthill`).

```anthill
fact seed(5)
fact seed("a")
rule isInt(?x: Int64) :- true
rule ints(?v) :- seed(?v), isInt(?v)
```

`seed` has no declaration, and its facts hold an `Int64` and a `String`. `isInt` has one clause, at
`Int64`. So the typing at load gives `?v` the type `Int64`, from `isInt`'s column (kernel-language
§5.3: a rule goal's columns give types to the clause's variables).

Today `ints` loads, and `ints(?v)` answers `5` (measured). A hidden test in front of `isInt`'s body
drops `"a"`. Decision 7 removes that hidden test. One of two things takes its place.

**3. The two ways.**

*Way A: a fact with no declared type is untyped.* `seed`'s column proves nothing, as an untyped
rule's column proves nothing. `ints` is refused at load: nothing proves that the value from `seed`
is an `Int64`. The program writes a check, or a typed rule over the facts:

```anthill
rule intsC(?v) :- seed(?v), SortDomain[T = Int64].check(?v), isInt(?v)

rule seedInt(?v: Int64) :- seed(?v)
rule intsT(?v) :- seedInt(?v), isInt(?v)
```

`intsC(?v)` and `intsT(?v)` each answer `5` (measured today). A fact's argument types are then `?`:
`fact seed(5)` is `TypedHead(seed, types(?), args(5))`. Decision 14 is withdrawn for a fact with no
declared type. A fact of an entity keeps the types its entity's fields declare.

*Way B: a fact is typed by its value* (decision 14 as recorded). `fact seed(5)` holds `Int64`.
`ints` loads as written. The load writes the goal `seed(?v)` at `Int64`, the type it inferred for
`?v`. The goal reaches `fact seed(5)`. It does not reach `fact seed("a")`. Nothing is tested while
the program runs. `ints(?v)` answers `5` (reasoned, not built).

**4. What separates them.**

| | way A: untyped | way B: typed by its value |
|---|---|---|
| `ints`, as written | refused at load | loads |
| what the program writes | a check, or a typed rule over the facts | nothing more |
| what decides that a value belongs to a type | the type's `SortDomain` alone: a written `check`, or a typed head's fill | the match of two type terms, and `SortDomain` |
| a fact and an untyped rule (`rule src(?n) :- ?n <=> 5`) | the same: neither gives a type | different: the fact gives a type, the rule gives none |
| a written domain: `Hue`'s lists `hr` and `hg`, and `fact palH(hb)` | the written check refutes `hb` | the fact holds `Hue`, so `hb` reaches the typed rule: an open point (§5, item 5) |
| a sort that refines another: `other(7)`, where a `Base` is asked | the check at `Base` decides it | the fact holds `Other` and the goal is at `Base`: how the two match is an open point (§5, item 2) |
| the cost | each rule that takes a value from such facts to a typed position writes a check; how many, is not counted | two open points have to be solved inside the match |

**5. Recommended: way A.** One place decides what belongs to a type: the type's `SortDomain`. A fact
and an untyped rule are then alike (decision 12). It is the rule the user gave for `go2` on
2026-12-19, and again here: "we can't pass untyped variable to typed rule", "but fact are untyped".

**Decided: way A** (decision 18). The user: "Agree with A".


### 2.14 An explicit bridge from the untyped world to the typed one (the user's, decision 19; reading confirmed; its design is a later proposal)

The user, 2026-12-20, on the program with two variants of `p` (decision 17): "actually we can
construct bridge between typed and untyped world,  which will answer both p variants.    But I
prefere, that usage of this bridge will be explicit".

**1. My reading.** A value with no type may not be passed to a typed rule (decisions 17 and 18). A
bridge is one written thing that does pass it. It tests the value against the column type of each
variant of the rule, and calls each variant the value fits. The program writes the bridge at the
call. Where it is not written, the call stays a load error.

**2. The bridge written by hand** (`docs/measurements/060-rewrite/bridge.anthill`).

```anthill
rule p(?x: Int64, ?y: String) :- ?y <=> "Int"
rule p(?x: String, ?y: String) :- ?y <=> "String"

fact seed(5)
fact seed("a")
fact seed(true)

rule pAny(?v, ?y) :- SortDomain[T = Int64].check(?v), p(?v, ?y)      -- the bridge over p:
rule pAny(?v, ?y) :- SortDomain[T = String].check(?v), p(?v, ?y)     -- one clause for each variant

rule whichB(?v, ?y) :- seed(?v), pAny(?v, ?y)                        -- the use is written: pAny, not p
```

| query | answers (measured on today's build) |
|---|---|
| `whichB(?v, ?y)` | `(5, "Int")` and `("a", "String")`; nothing for `true` |
| `pAny(5, ?y)` | `"Int"` |
| `pAny(true, ?y)` | none |

`pAny` is untyped, so `whichB` may pass it a value with no type. Inside `pAny`, each clause checks
the value, and then calls `p` at a type the load knows. So this program loads under decisions 17
and 18 as it is written. The language needs nothing new for it.

**3. What a bridge in the language would add.** The load would build `pAny` itself, from the
variants of `p` it knows. The program would only say where to use it. With a placeholder word:

```anthill
rule which(?v, ?y) :- seed(?v), bridge p(?v, ?y)
```

`bridge p(?v, ?y)` means the two clauses of `pAny` above.

- With one variant, the bridge is the written check. `bridge isInt(?v)` means
  `SortDomain[T = Int64].check(?v), isInt(?v)`. The program does not repeat the type.
- With variants that other sorts add, the bridge has them all. The test
  `a_typed_head_may_join_the_predicate_its_carrier_exposes` has `rule which(?v, ?tag) :- seed(?v),
  Spec.p(?v, ?tag)`, where the sorts `A` and `B` each give `Spec.p` a clause. It would be written
  `seed(?v), bridge Spec.p(?v, ?tag)`. By hand, the writer of `which` names `A` and `B`, and adds
  a clause each time a sort is added.
- Everything is decided at load: which variants there are, and the check of each. What runs is the
  checks. The reader sees the word at the call.

It does the work that today's hidden test in front of each clause's body does, but only where the
program writes the word.

**4. Confirmed, and how it is written (the user, 2026-12-20).** On the reading above: "Yes,
something like this.   We support hight-order rule fragment, so it can be   bridge(p,  ?v, ?y) or
untype(p)(?v, ?y):  will ise". The message ends there. So the bridge needs no new keyword. It is
written with the higher-order rules the language has. The placeholder `bridge p(?v, ?y)` of
point 3 is gone.

What the language has today (read in the spec and the standard library, not run for this): a goal
whose relation is a variable. `rule induction(?P, ?lo, ?hi) :- ?P(?lo), …`, in
`stdlib/anthill/prelude/int64.anthill`, takes a rule as its argument `?P` and asks it as a goal,
`?P(?lo)`. Kernel-language: "A goal a builtin turns into another — a predicate argument applied,
`?P(x)` — is proved as the goal it turns into."

| spelling | how it reads |
|---|---|
| `seed(?v), bridge(p, ?v, ?y)` | One goal. The rule's name is the first argument. The rule's arguments follow it. |
| `seed(?v), untype(p)(?v, ?y)` | `untype(p)` is the rule `p` with no column types: the rule written by hand as `pAny` in point 2. The goal asks it. |

No choice between the two is made.

**5. Now, or later as a proposal of its own?** The user: "proposal for this later.", and then:
"(or now -- what you think, better design bridge now or later as separate proposal>?)". My answer:
later, as a proposal of its own.

- 060 does not need it. The bridge written by hand loads under the decisions as they stand
  (point 2, measured). 060 says which calls are refused. The bridge is a shorter way to write the
  checks.
- The bridge is built on what 060 defines: which values are proven, and the stored rule head with
  its argument types, from which the load reads the variants of `p`. Part of that is still open
  (§5).
- It has questions of its own, enough for a proposal (point 6).
- The draft of 060 is over its size limit already.
- The count of refused programs (§5, item 6) will say how urgent it is.

The cost of "later": one kind of program has no hand-written form that stays open. In `rule
which(?v, ?tag) :- seed(?v), Spec.p(?v, ?tag)`, the sorts `A` and `B` each give `Spec.p` a clause.
By hand, `which` names `A` and `B`, and gets a new clause each time a sort is added. Until the
bridge exists, such a program is written that way.

**6. For that proposal.**

- Which of the two spellings.
- A rule's name held in a variable, `untype(?P)`: the load does not know the variants then.
- Variants that a later load adds. The standard library is loaded and sealed before a program.
- A column at a type parameter. The check needs the type the citation fixes, as `go2`'s does.
- The cost. One check for each variant at each call, and a check of a list goes over the list.


### 2.15 A typed column of the clause that a goal of its body binds at an untyped column (decided: way 1, decision 20)

This is §5, item 8. It is a hole in the proof list of the draft's §3, which counts "one of the
clause's own typed columns" as proven.

**1. The program** (`docs/measurements/060-rewrite/owncol.anthill`).

```anthill
fact seed(5)
fact seed("a")

rule ownBig(?v: Int64) :- seed(?v), gt(?v, 3)
```

The rule head says `?v` is an `Int64`. `seed` has no declared type, so its column is untyped
(decision 18). `gt` is an operation, and an operation's parameter is a typed position
(decision 9).

The query is `ownBig(?v)`, with `?v` unbound.

**2. Today.** It answers `5`, with no warning (measured). `"a"` is dropped before `gt` is asked:
the test in front of the body waits while `?v` is unbound, and runs when `seed` binds it (§2.4;
read, not traced).

**3. Under the decisions so far.** Decision 7 removes the test in front of the body. `ownBig`
becomes

```anthill
rule ownBig(?v) :- seed(?v), gt(?v, 3), SortDomain[T = Int64].fill(?v)
```

The draft's §3 takes `?v` as proven at `gt(?v, 3)`, because it is a typed column of the clause. So
the clause loads. The query then runs like this:

1. `seed(?v)` gives `5`. `gt(5, 3)` holds. The fill tests `5`. Answer: `5`.
2. `seed(?v)` gives `"a"`. `gt("a", 3)` is asked. An operation is given a `String` where it
   declares an `Int64`.

Measured by hand, with the clause written out as above (`ownBig3`): the answer `5`, and

> warning: `anthill.prelude.PartialOrd.gt` compares String against Int64 — two DIFFERENT literal
> sorts, which have no common order, so the goal is UNDECIDED rather than false. […]
> note: the search is INCOMPLETE […]

So a typed position got a value of another type. The reason: the rule head's type proves the value
that the **caller** passed. It proves nothing about a value that a goal of the **body** gave.

**4. Three ways.**

*Way 1: the load refuses the clause, and the program writes the check.* A typed column of the
clause is proven until a goal of the body has its variable at an untyped column. After that goal
it is a value from an untyped column, like any other (decisions 17 and 18).

- `ownBig` as written is refused at load: `seed` may give `?v` a value that is no `Int64`.
- With the check written, it loads:
  `rule ownBigC(?v: Int64) :- seed(?v), SortDomain[T = Int64].check(?v), gt(?v, 3)`.
- Or the value is taken through a typed rule over the facts:
  `rule seedInt(?v: Int64) :- seed(?v)` and `rule ownBigT(?v) :- seedInt(?v), gt(?v, 3)`.
  `seedInt` loads as before: no goal after `seed(?v)` takes `?v` at a typed position, and
  `seedInt`'s fill tests the value after the body (decision 4).
- The order of the goals counts. `rule ownFirst(?v: Int64) :- isInt(?v), seed(?v)` loads: when
  `isInt` takes `?v`, no goal has had it at an untyped column.
- This is decision 7 read strictly: "the load refuses a call that passes a value nothing proves".

*Way 2: the load tests the column where the body binds it, and nothing is written.* The fill of
the rule head's column stands right after the first goal that has the variable at an untyped
column, and not at the end of the body:

```anthill
rule ownBig(?v) :- seed(?v), SortDomain[T = Int64].fill(?v), gt(?v, 3)
```

- Nothing to write. The rule head's type stays a proof.
- The place of the test depends on the body. To know where a list is walked, the reader finds the
  first goal with an untyped column. That is a walk the program does not show (decision 1).
- Where that goal leaves the variable unbound, the fill lists values there, before the later goals
  bind anything. For a type with endlessly many values, such as a list, the search may not end
  (reasoned, not run). A test that waits for the binding would avoid this. That is the guard,
  which 077 removes.

*Way 3: leave it.* The column counts as proven everywhere in the body. A typed position can then
get a value of another type, as in point 3.

**5. What each program does.** The columns "way 1" to "way 3" are reasoned. Where "by hand" names
a clause, that clause was measured on today's build.

| program | today (measured) | way 1 | way 2 | way 3 |
|---|---|---|---|---|
| `ownBig(?v)`, as written | `5` | refused at load | `5` (by hand, `ownBig2`) | `5`, with the warning and an incomplete search (by hand, `ownBig3`) |
| `ownBigC(?v)`, the check written | `5` | loads; `5` | loads; `5` | loads; `5` |
| `ownBigT(?v)`, through `seedInt` | `5` | loads; `5` | loads; `5` | loads; `5` |

**6. What way 1 costs.**

- More to write: a check, or a typed rule over the facts.
- In `ownBigC` the value is tested twice: by the written check, and by the fill after the body.
  The load could leave out the second where the body has proven the value. Not decided.
- One sentence of kernel-language §5.3 changes. It was approved on 2026-12-19, while the test in
  front of the callee's body still existed: "The clause proves the type itself: with a check at
  the parameter, or with the head's bound." Its example `rule go(?x: A, ?t) :- vals(?t, ?x),
  Wrap[T = A].el(?x)` would be refused. It would load with the check written after `vals`.
- The same holds for a part of a typed column, such as the first element of a list that the rule
  head types.

**7. Recommended: way 1.** It is the rule already decided, read strictly. It is the same rule as
decisions 17 and 18: a value from an untyped column needs a written check.

**Decided: way 1** (decision 20). The user: "yes,  way 1".

*After decision 29 (2026-12-21).* Point 3 above runs the clause in the lowering "the body, then
the fill". Decision 29 corrects that lowering: the test runs at the moment `seed` gives the value,
as it does today (point 2). So the reason for way 1 is gone. The refusal is taken back by
decision 30 (§2.28).


### 2.16 Is the result of a host operation proven? (decided: yes, way 1, with a debug switch; decision 21)

This is §5, item 4, and item 2 of the draft's §10. The draft's §3 counts "the result of an
effect-free operation, at its declared type" as proven.

A **host operation** is an operation whose code is outside the language: a function of the host,
bound to the operation's name. `Int64`'s `add` is one (`add(a: Int64, b: Int64) -> Int64
@[host_implemented]`). The load cannot check what a host function returns against the declared
result type.

**1. The program** (from the 077 record, `docs/design/077-s3b-check-member.md`, "Row 1's junk,
handed in by a host". It was measured there with a host function written for the probe. It is not
run again here: it needs host code.)

```anthill
operation junk() -> List[T = Int64]      -- a host function; it returns cons(head: 5, tail: "junk")

rule memX(?x: Int64, ?l)
  :- (?l <=> cons(head: ?x, tail: ?)) | (?l <=> cons(head: ?, tail: ?t), memX(?x, ?t))

rule viaRule(?n) :- memX(5, junk()), ?n <=> 1
```

`junk` declares that it returns a list of `Int64`. Its host function returns a list whose tail is
the string `"junk"`. That value is no list of `Int64`.

`memX(?x, ?l)` holds if `?x` is an element of `?l`. Today the load infers the type of `?l`,
`List[Int64]`. In the new design the rule head writes it, `?l: List[T = Int64]`.

**2. Today** (measured in the record).

| goal | answers today | why |
|---|---|---|
| the query `memX(5, junk())` | none | the value is tested where it enters, and the test finds `"junk"` |
| `viaRule(?n)` | `1` | inside a clause the call's result is trusted, and nothing tests it |

So today one call is tested in a query and trusted in a clause. Kernel-language §5.3 has the
query's side: "A value from outside is checked where it enters. Where a host's `junk()` returns
`cons(head: 5, tail: "junk")`, `memX(5, junk())` is refuted".

**3. Three ways.**

*Way 1: a host operation's result is proven at its declared type, as any operation's result is.*
Nothing tests it, in a clause or in a query. `memX(5, junk())` answers: `5` is the first element,
and nothing looks at the tail. A host function that returns a value outside its declared type is a
fault of the host function. The host function's own tests are where it is found.

*Way 2: a host operation's result is no proof.* A clause that passes it to a typed position writes
a check: `?l <=> junk(), SortDomain[T = List[T = Int64]].check(?l), memX(5, ?l)`. `Int64`'s
arithmetic is host operations, so `gt(add(?a, 1), 3)` would need a written check of `add`'s result
too. A rule for results that are lists only would be a rule by the kind of type, which decision 2
excludes.

*Way 3: the result is tested where the host returns it.* The program writes nothing. Each call of
a host operation tests its result against the declared type. For a list that is a walk over the
list at each call, and the program does not show it (decision 1).

**4. What each does** (ways 1 to 3 are reasoned; nothing is built).

| goal | today | way 1 | way 2 | way 3 |
|---|---|---|---|---|
| the query `memX(5, junk())` | none | answers | refused at load; with the check written: none | none |
| `viaRule(?n)` | `1` | `1` | refused at load; with the check written: none | none |
| `gt(add(?a, 1), 3)`, `?a` proven | answers by `?a` | the same, no test | refused at load until `add`'s result has a written check | the same, with one test of an `Int64` at each call |

**5. Recommended: way 1.** An operation's declared result type is the operation's promise. For an
operation with a body, the load checks the body against it. For a host operation, the author of
the host function keeps it. It is what a clause does today (`viaRule`). It changes the query:
`memX(5, junk())` answers, and the sentence of kernel-language §5.3 quoted in point 2 goes.

**Decided: way 1, with a debug switch** (decision 21). The user: "yes,  also let introduce debug
flag,  which will do check (and output diagnostic and fail is result is invalid), but will be
disabled by default."

**6. The debug switch.**

- Off by default. Then nothing tests a host result (way 1).
- On: each result of a host operation is tested against the operation's declared result type,
  where the host returns it. This is way 3, chosen by the person who runs the program.
- At a result that is not of the declared type: a diagnostic that names the operation, the
  declared type and the value. Then the run fails. I read "fail" as: the run stops with an error.
  It is not a goal with no answer, which would hide the fault.
- With the switch on, the query `memX(5, junk())` stops at `junk`'s result.
- Not chosen: the switch's name, and its form (an option of the command line, a setting of the
  knowledge base). It is built with the rest of 060.


### 2.17 A value written in the program, at a sort that writes its own domain (way 4 was decided and then taken back; decided by decision 23, §2.20)

This is §5, item 5, and 3.12. The draft's §3 counts "a literal, or a construction of proven parts"
as proven.

**1. What a written domain is.** A sort's domain is the relation that lists its values: its
`SortDomain`. For a sort with constructors the load derives it, with one clause for each
constructor. Then every value built with the sort's constructors is in the domain. A sort may
write its domain itself instead (proposal 077 §9). A written domain may list fewer values than
the constructors build.

No source file of the standard library or of the examples writes a domain (searched for
`provides … SortDomain`). The tests do.

**2. The program** (`docs/measurements/060-rewrite/writtendomain.anthill`).

```anthill
sort Hue
  entity hr
  entity hg
  entity hb
  provides anthill.reflect.SortDomain[T = Hue] where
    rule fill(hr) :- true
    rule fill(hg) :- true
  end
end

rule isHue(?h: Hue) :- true

rule litR() :- isHue(hr)
rule litB() :- isHue(hb)
```

`Hue` has three constructors. The domain it writes lists `hr` and `hg`. It leaves out `hb`.

The block writes `fill` only, and no `check`. Where a block writes no `check`, the load derives
the `check` from the `fill`, so the two agree on every value. Measured today: `rule chkR() :-
SortDomain[T = Hue].check(hr)` holds, `rule chkB() :- SortDomain[T = Hue].check(hb)` answers
nothing, and `rule fillH(?h) :- SortDomain[T = Hue].fill(?h)` answers `hr` and `hg`. A block may
write its own `check` too. The standard library says so at `check`
(`stdlib/anthill/reflect/reflect.anthill`): "A `SortDomain` block may write its own; else its
`check` is derived from its `fill`, so the two agree on every value (decision (A), 2026-12-10)."

**3. Today** (measured).

| query | answers today |
|---|---|
| `isHue(?h)` | `hr`, `hg` |
| `isHue(hr)` | true |
| `isHue(hb)` | none |
| `litR()` | true |
| `litB()` | none |

Today a test stands in front of `isHue`'s body. The load skips it where the caller has proven the
value. A written value counts as proven only where no domain is written, so at `Hue` the test
runs, and it refuses `hb`.

**4. Under the decisions so far.** The test in front of the body is gone (decision 7). The draft
takes `hb` as proven, because the program wrote it with a constructor of `Hue`. So `isHue(hb)`
runs no test, and `litB()` holds. But `isHue(?h)` lists `hr` and `hg` only. The rule would hold of
a value that it does not list.

**5. Three ways.**

*Way 1: where a domain is written, what the load knows of a value is no proof, and the program
writes the check.* This is today's rule kept: a value the program wrote is in its type's domain
only where the domain is derived.

- `litR` and `litB` as written are refused at load: nothing proves that the value is in the domain
  `Hue` writes.
- With the check written they load: `rule litRC() :- SortDomain[T = Hue].check(hr), isHue(hr)`
  holds, and `rule litBC() :- SortDomain[T = Hue].check(hb), isHue(hb)` answers nothing (both
  measured today).
- A query is typed as a clause is. The query `isHue(hr)` is refused too, and is written
  `SortDomain[T = Hue].check(hr), isHue(hr)`. Today a query does not read that bracket (measured:
  "a companion receiver's type bracket is not read in a query pattern"). So for way 1 a query
  must be made to read it, or the query asks a rule that writes the check.
- The same for a value in a field of an entity. Over `entity palette(main: Hue)`, `fact
  palette(main: hr)` and `fact palette(main: hb)`, the goal `palette(main: ?h)` gives `hr` and
  `hb` (measured today). `rule viaP(?h) :- palette(main: ?h), isHue(?h)` is refused, and `rule
  viaPC(?h) :- palette(main: ?h), SortDomain[T = Hue].check(?h), isHue(?h)` loads and answers `hr`
  (measured today).
- Nothing new is built. The cost: a check is written even for `hr`, which the domain lists.

*Way 2: the load asks the domain.* A written value with no variable in it is tested at load, by
the domain's own check.

- `litR` loads as written, and nothing tests `hr` when the program runs.
- `litB` is a load error: "`hb` is not in the domain of `Hue`". So is `fact palette(main: hb)`.
- A written value with a variable in it cannot be tested at load. The program writes the check, as
  in way 1.
- New: the load runs a rule of the program while it loads, the domain's check. (A `constraint` is
  checked at load already.) A check that does not end needs a limit there.
- The load's answer is right only while the domain answers the same later. A domain written over
  facts that the program adds while it runs does not.

*Way 3: leave it.* A written value is proven by its constructor. `litB()` holds, though
`isHue(?h)` does not list `hb`.

**6. What each does** (ways 1 to 3 are reasoned; nothing is built).

| program | today (measured) | way 1 | way 2 | way 3 |
|---|---|---|---|---|
| `litR()`, as written | true | refused at load | loads; true | loads; true |
| `litB()`, as written | none | refused at load | a load error: `hb` is not in `Hue`'s domain | loads; true |
| `litRC()`, the check written | true | loads; true | loads; true | loads; true |
| `litBC()`, the check written | none | loads; none | loads; none | loads; none |
| the query `isHue(hb)` | none | refused; with the check written: none | an error: `hb` is not in `Hue`'s domain | true |

**7. Weighed and left out.** The callee tests the value, as today. That is the test in the
callee, which decision 7 removed.

**8. Recommended before the user's question of point 9: way 1.** It is today's rule kept, and the
rule of decisions 17, 18 and 20: what is not proven needs a written check. Nothing shipped writes
a domain, so the extra checks are written by nobody today. Way 2 can be added later, as the bridge
can: it changes no program that loads under way 1. Superseded by point 15.

**9. The user's question (2026-12-20).** "Not sure,  when SortDomain and constructor different,
let think.  I'm not sure that we should run check,  because hb is entity of Hue.  Why isHue(hb) is
wrong ? Can we refuse user SortDomain  for sort with constructors ?" Then: "It is not answer yet,
need to think a little", and "Maybe you can give me a more thoughts on this theme?"

**10. Why `isHue(hb)` answers nothing today.** Because of one rule of proposal 077, §9 (user,
2026-12-10): "A written domain may list fewer values than its type has, and a typed column then
answers only those". Under that rule "is a `Hue`" has two meanings:

- For the load, a `Hue` is a value built by `hr`, `hg` or `hb`. The load uses this meaning for
  everything it checks: a value the program writes, an operation's body against its result type,
  a field of an entity.
- For a typed column, a `Hue` is a value that `Hue`'s domain lists: `hr` or `hg`.

`hb` is a `Hue` in the first meaning, and not in the second. Nothing else makes `isHue(hb)` wrong.

**11. What the two meanings cost.** At such a sort, nothing the load knows is a proof. Three
cases (`writtendomain.anthill`, `subset.anthill`):

| what the load knows | the program | today (measured) |
|---|---|---|
| a value the program writes | `rule litB() :- isHue(hb)` | none |
| an operation's result | `operation pick() -> Hue = hb` and `rule viaPick() :- isHue(pick())` | none |
| a field of an entity | `rule viaP(?h) :- palette(main: ?h), isHue(?h)`, over `fact palette(main: hb)` | `hr` only |

Today the test in front of `isHue`'s body catches all three. In the new design that test is gone.
So each of the three needs a rule of its own: a written check (way 1), or the load running the
domain (way 2). Both ways exist for this one feature only.

**12. Way 4 (the user's): a sort with constructors may not write its domain.** Its domain is
always the one the load derives from its constructors.

- "Is a `Hue`" has one meaning, at load and when the program runs: built by `Hue`'s constructors.
- `isHue(hb)` holds, and `isHue(?h)` lists `hr`, `hg` and `hb`. No check runs for a value the
  program wrote: the load knows it is a `Hue`.
- The draft's §3 is right as it stands. A written value, an operation's result and a field of an
  entity are proofs, at every sort with constructors.
- `SortDomain[T = Hue].check(?x)` is then one thing only: the test of a value that comes from an
  untyped column. It asks whether the value was built by `Hue`'s constructors.
- The `Hue` of point 2 is a load error: `Hue` has constructors, so its domain is derived.

**13. What way 4 takes away, and what is written instead.**

A subset of a sort is written as a rule over the sort (`subset.anthill`, measured today):

```anthill
sort Tint
  entity tr
  entity tg
  entity tb
end

rule isTint(?t: Tint) :- true
rule warm(?t: Tint) :- (?t <=> tr) | (?t <=> tg)
rule warmOnly(?t: Tint) :- warm(?t)
```

| query | answers today |
|---|---|
| `isTint(?t)` | `tr`, `tg`, `tb` |
| `isTint(tb)` | true |
| `warm(?t)` | `tr`, `tg` |
| `warm(tb)` | none |
| `warmOnly(?t)` | `tr`, `tg` |

A rule that wants warm tints only calls `warm(?t)` in its body. The subset is a relation with a
name. The type keeps one meaning.

- Another order of listing a sort's values is a rule of the author's own, as 077 says for a
  generator from outside the type.
- Who writes a domain today: no file of the standard library or of the examples. 17 test files
  write a `SortDomain` block (found by search; not sorted by whether the sort has constructors).
- It withdraws two rules of 077 for a sort with constructors: "A sort that defines its own domain
  writes its provision" (§1), and "A written domain may list fewer values than its type has" (§9,
  2026-12-10).

**14. What way 4 leaves as it is.**

- A sort with no constructors: `Int64`, `String`; a sort that others refine (`sort Base end`);
  `Set`, `Map`, `Stream`. The load derives nothing there. Its domain is the standard library's, or
  it has none (3.9).
- A subset as a type of its own: a column typed `Warm`, so that the load knows a value is warm. If
  it is wanted later, it is a sort with its own name, and `Hue` keeps one meaning. Not designed.
- Weighed: a written domain allowed where it lists every constructor, in another order. The load
  would have to see that two sets of rules give the same values. Little gain. Not recommended.
- Measured on the way (`subset-odd.anthill`): a block that also writes `rule fill(5) :- true`
  loads, and `isOdd(?o)` does not list `5`.

**15. Recommended: way 4.** It removes the question of this section instead of answering it. One
meaning of "is a `Hue`" is what lets the load decide everything about types (decision 17). Ways 1
and 2 keep two meanings and pay for it at every value the load knows.

**Decided: way 4** (decision 22). The user: "ok,  let it will be way 4".


### 2.18 A written domain at a sort with no constructors of its own (way C is out; decided by decision 23, §2.20; point 6 follows from decisions 7, 23 and 24)

Decision 22 says: a sort with constructors may not write its domain. This section is about a sort
that has no constructors of its own, and writes a domain.

**1. The program** (`docs/measurements/060-rewrite/refined.anthill`; it is the program of the test
`wi_v69ps_s3b3_trust_widened_test`, cut down).

```anthill
sort Shape
  provides anthill.reflect.SortDomain[T = Shape] where
    rule fill(circle(r: 1)) :- true
  end
end

enum Circle requires Shape
  entity circle(r: Int64)
end

rule isShape(?s: Shape) :- true
rule isCircle(?c: Circle) :- true
rule litC2() :- isShape(circle(r: 2))
```

`Shape` has no constructors. `Circle` refines it (`requires Shape`), so every `Circle` is a `Shape`
for the load. `Shape` writes a domain that lists one value, `circle(r: 1)`.

**2. Today** (measured).

| query | answers today |
|---|---|
| `isShape(?s)` | `circle(r: 1)` |
| `isShape(circle(r: 1))` | true |
| `isShape(circle(r: 2))` | none |
| `isCircle(circle(r: 2))` | true |
| `litC2()` | none |

So "is a `Shape`" has two meanings here too. For the load, `circle(r: 2)` is a `Circle`, and a
`Circle` is a `Shape`. For a typed column, a `Shape` is what `Shape`'s domain lists. It is the
case of `Hue` and `hb` again (§2.17, point 10).

The same sorts with no written domain (`sort Figure end`, `enum Square requires Figure`, measured):
`isFigure(square(s: 2))` is true, and `isFigure(?f)` answers once and leaves `?f` unbound. The fill
lists nothing there.

**3. Three ways.**

*Way A: decision 22 as it stands.* Only a sort with constructors is refused. `Shape` may write its
domain. At `Shape` the two meanings stay, and the question of §2.17 stays for such sorts: a value
the load knows to be a `Shape` is no proof there.

*Way B: a sort that other sorts refine may not write its domain either.* Its values are the values
of the sorts that refine it, and the load knows them. But which sorts refine a sort can change
when a later file is loaded: `Shape` with a written domain loads, and a later file adds `enum
Circle requires Shape`. Then one of the two files must be refused.

*Way C: no program writes a domain.* A `SortDomain` block in a program is a load error. The load
derives every domain from what the sort's declaration says its values are: its constructors, or
the sorts that refine it. The domains of `Int64`, `String` and the like belong to the standard
library.

- One rule. It does not depend on the order of loading.
- "Is a `T`" has one meaning for every sort.
- Nothing shipped writes a domain (§2.17, point 13). Today the standard library writes none in its
  source either: the load builds the domains of its primitives.
- Not touched: a sort for which the load derives no domain today (`Set`, `Map`, `Stream`). It has
  none, as today (3.9, and 077's question 9).

**4. What each does to the program.**

| | `Shape`'s block | `isShape(circle(r: 2))` |
|---|---|---|
| today (measured) | loads | none |
| way A | loads | needs a way of §2.17 again |
| way B | a load error | true |
| way C | a load error | true |

Ways A to C are reasoned; nothing is built.

**5. Recommended: way C.** It is decision 22 for every sort: the load is the only author of a
domain.

**Way C is out** (the user, 2026-12-20: "But actually,  we need ability to write SortDomain."). The
question continues in §2.19.

**6. What the decided rules give here** (2026-12-20; it follows from decisions 7, 23 and 24, and is
decision 26). `Circle requires Shape` says that every `Circle` is a `Shape`. `Shape`'s written
domain lists one circle. Decision 23 says which of the two holds: a type is its check, so
`circle(r: 2)` is not a `Shape`.

- `rule litC2() :- isShape(circle(r: 2))`: the load runs `Shape`'s check on the written value. It
  fails: a load error. `litC1()` loads.
- `rule viaCircle(?c: Circle) :- isShape(?c)`: `?c` is a `Circle`. Decision 24's first outcome
  needs every value of the goal's type to be of the column's type. With a hand-written domain at
  `Shape` the load cannot tell that. So it is the third outcome: a load error, and the program
  writes the check, `rule viaCircleC(?c: Circle) :- SortDomain[T = Shape].check(?c), isShape(?c)`.
- Where the wider sort writes no domain (`Figure`, §2.21), every value of a sort that refines it
  passes its check, and "refines" is the proof.

Measured today: `viaCircle(circle(r: 2))` answers nothing (`refined.anthill`; the test in the
callee, which decision 7 removes). `viaCircleC` is refused at load today, "type mismatch in
viaCircleC.c (rule-bound): expected Circle, got Shape" (`refined2.anthill`). So the written check
at the wider sort is new work, as the check at the narrower sort is (§2.21, point 3).

It is today's rule for which values need a test (`domain_holds_every_value` in
`kb/typing/trusted_columns.rs`: a value needs none only where no sort its type reaches writes its
domain), with decision 7's change: the caller writes the test that the callee ran.


### 2.19 Hand-written domains are needed: is decision 22 taken back? (decided: yes, choice 2; decision 23)

**1. The user (2026-12-20).** On way C of §2.18: "What means - load is only author of domain,
that it is impossible to write SortDomain 'by hands'?". Then: "But actually,  we need ability to
write SortDomain. So,  maybe back previous decision,  and think,  that if we have SortDomain then
check is also derived from SortDomain ?", and: "But if we have constant ....  can we find example
wth non-constant?"

My reading: hand-written domains stay. Where a sort writes its domain, the written domain is what
"is a value of the sort" means, and the check is derived from it (it is built so today, 077 §9).
A constant can be tested with that check while loading. The question is what happens to a value
that is not a constant.

So way C of §2.18 is out. Decision 22 (way 4 of §2.17) is in question.

**2. An example with no constants** (`docs/measurements/060-rewrite/pairdomain.anthill`).

```anthill
sort Colour
  entity red
  entity green
  entity blue
end

sort Pair
  entity pair(a: Colour, b: Colour)
  provides anthill.reflect.SortDomain[T = Pair] where
    rule fill(pair(a: ?a, b: ?b))
      :- SortDomain[T = Colour].fill(?a), SortDomain[T = Colour].fill(?b), ?a != ?b
  end
end

rule isPair(?p: Pair) :- true

rule litSame() :- isPair(pair(a: red, b: red))          -- a value with no variable
rule litDiff() :- isPair(pair(a: red, b: green))        -- a value with no variable
rule withRed(?c: Colour) :- isPair(pair(a: red, b: ?c)) -- a value with a variable
```

`Pair`'s constructor builds nine pairs. The domain that `Pair` writes lists six: the pairs of two
different colours. The domain is one rule with variables and a condition. It is no list of
constants. No list of constructors can say "the two colours differ".

**3. Today** (measured).

| query | answers today |
|---|---|
| `isPair(?p)` | the six pairs of two different colours |
| `litSame()` | none |
| `litDiff()` | true |
| `withRed(?c)` | `green`, `blue` |

Today the test in front of `isPair`'s body gives these answers. Decision 7 removes it.

**4. What the load can do, and what it cannot.**

- `pair(a: red, b: red)` has no variable. The load can run the derived check on it while loading.
  It is not in the domain: a load error. `pair(a: red, b: green)` is in the domain: proven, and
  nothing runs later.
- `pair(a: red, b: ?c)` has a variable. Whether it is in the domain depends on `?c`, which is
  known only when the program runs. The load cannot decide. So a test must run when the program
  runs. Either the program writes it, or the load puts it there unwritten, which is the test in
  the callee that decision 7 removed.

With the check written (measured today): `rule withRedC(?c: Colour) :- SortDomain[T =
Pair].check(pair(a: red, b: ?c)), isPair(pair(a: red, b: ?c))` answers `green`, `blue`.

A value built into the clause's own typed column needs no written check, because that column's
fill tests it after the body (decision 4). Measured today: `rule mkPair(?c: Colour, ?p: Pair) :-
?p <=> pair(a: red, b: ?c)` answers `(green, pair(a: red, b: green))` and `(blue, pair(a: red, b:
blue))`.

**5. The two choices that hold together.**

*Choice 1: the constructors decide (decision 22 stays).* A sort with constructors may not write
its domain. A hand-written domain stays possible where the load knows nothing of the sort's
values: a sort with no constructors that no sort refines (way B of §2.18).

- `Pair`'s block is a load error. The six pairs are written as a rule over the sort (measured
  today, over `sort Duo` with the same constructor and no block): `rule distinct(?d: Duo) :- ?d
  <=> duo(a: ?a, b: ?b), ?a != ?b` answers the six pairs, and `isDuo(?d)` answers nine.
- A rule that wants pairs of different colours calls `distinct` in its body.
- "Is a `Pair`" has one meaning. The load proves every written value.

*Choice 2: the written domain decides (decision 22 is taken back).* A sort may write its domain,
with constructors or without. Where it does, the rule is:

1. The domain's check decides what is a value of the sort. The check is derived from the written
   `fill`, or written.
2. A value with no variable in it is tested by the load, with that check. Outside the domain: a
   load error.
3. A value with a variable in it is no proof. It goes to a typed position only after a written
   check, or as the clause's own typed column.

- It is the rule of decisions 17, 18 and 20 once more: what the load cannot prove needs a written
  check.
- `?p: Pair` both lists and tests the six pairs, in every rule that types a column so. This is
  what the present 060 §2.2 decided: "Domain-defining, not a generator hint".
- New to build: the load runs a check while loading (point 2). A query must be able to write a
  check with its bracket (§2.17, way 1).
- Not solved: an operation whose result type is such a sort, and whose body builds the value from
  a variable part (`operation mk(c: Colour) -> Pair = pair(a: red, b: c)`). The load cannot decide
  it, and an operation body has no place for a written check. It would be refused; the value is
  built by a typed rule instead, as `mkPair` is.
- At such a sort a constructor alone never proves a value.

**6. What each does to the program.**

| | `Pair`'s block | `litSame()` | `litDiff()` | `withRed(?c)` as written | with the check written |
|---|---|---|---|---|---|
| today (measured) | loads | none | true | `green`, `blue` | `green`, `blue` |
| choice 1 | a load error | | | | |
| choice 2 | loads | a load error: not in `Pair`'s domain | true; nothing runs | refused at load: write the check | `green`, `blue` |

Choices 1 and 2 are reasoned; nothing is built.

**7. Recommended: choice 2, if a sort with constructors needs a domain of its own.** It keeps what
060 §2.2 and 077 §9 decided, and it follows the rule already decided for every value the load
cannot prove. Choice 1 is simpler, and enough if hand-written domains are needed only at sorts
with no constructors. Which need there is, the user knows. Not decided.


### 2.20 The theoretical view: a refined type, `OddInt` (decided: a type is its check, decision 23)

**1. The user (2026-12-20).** "I think usually, it will not-been hand-written,  but I see some
potential, in keeping custom SortDomain.  I can't say exactly.   Can we abstract act, and think
from theoretical point of view -- assume we can have OddInt,  which have only Odd-s Int64". Then:
"Yes,  refined types is user-based SortDomains", and: "And this means, that we should call check
on any untyoed constants".

**2. What a refined type is.** A refined type is a base type and a condition. `OddInt` is the
`Int64`s `n` for which `n mod 2 = 1`. The theory (refinement types; predicate subtypes in PVS)
says four things about it:

- a. **Refined to base needs nothing.** Every `OddInt` is an `Int64`. It may go wherever an `Int64`
  is expected, with no test.
- b. **Base to refined needs a proof of the condition.** An `Int64` goes where an `OddInt` is
  expected only if something proves that it is odd. There is no third way: the proof is found
  before the program runs, or a test runs while it runs.
- c. **The form of a value says nothing.** `3` and `4` have the same form. A refined type has no
  constructors of its own: its values are values of its base.
- d. **Operations of the base give values of the base.** `add(?a, ?b)` of two `OddInt`s is an
  `Int64`, and it is even. A result needs its own proof to be an `OddInt`.

**3. One statement covers it: a type is its check.** "`v` is a `T`" means that
`SortDomain[T = T].check(v)` holds. Typing at load is then the load proving that goal for each
value the program writes at a typed position. The load runs the check on the written value as far
as it can. Three outcomes:

| outcome | what the load does | example at `OddInt` |
|---|---|---|
| the check holds | the value is proven; nothing runs later | `isOdd(3)` |
| the check fails | a load error | `isOdd(4)` |
| the load cannot finish it: a condition waits on a variable | the value is not proven; the program writes the check | `isOdd(?n)` after `seed(?n)` |

This is the user's sentence: where a sort has a `SortDomain`, the check the load does is derived
from that `SortDomain`. It is one rule for every type (decision 2):

- At a sort with constructors and a derived domain, the check asks for a constructor of the sort
  and for the parts' types, and nothing else. So it never waits once the parts are proven. That
  is the draft's "a literal, or a construction of proven parts" is proven.
- At a sort with a hand-written domain, the check has a condition. A constant decides it. A
  variable may leave it open. `pair(a: red, b: ?c)` at `Pair` (§2.19) waits on `red != ?c`.
- A value from an untyped column: the load knows nothing of it, so nothing is decided (decisions
  17 and 18).

A written check is a proof made while the program runs. After it, the load knows the value's type.
A stronger prover could decide more at load later (the project has a generator for an SMT solver).
Nothing else would change: it is one more way to reach the first row of the table.

**4. Points a and b follow from the same statement.**

- Down, `3` at `OddInt`: the load runs `OddInt`'s check on `3`. No declaration that `OddInt` is
  over `Int64` is needed for it.
- Up, an `OddInt` at `Int64`: `OddInt`'s check begins with `Int64`'s (`SortDomain[T =
  Int64].fill(?n)`). So a value proven at `OddInt` is proven at `Int64`. The load reads that off
  the written rule, or the sort declares its base.

**5. What today's build does** (measured, `docs/measurements/060-rewrite/oddint/`, nine programs
with one rule each).

```anthill
sort OddInt
  provides anthill.reflect.SortDomain[T = OddInt] where
    rule fill(?n) :- SortDomain[T = Int64].fill(?n), Int64.mod(?n, 2, 1)
  end
end

rule isOdd(?n: OddInt) :- true
fact seed(3)
fact seed(4)
```

| program | today |
|---|---|
| `rule chk3() :- SortDomain[T = OddInt].check(3)` | true |
| `rule chk4() :- SortDomain[T = OddInt].check(4)` | none |
| the query `isOdd(?n)` | one conditional answer; `?n` stays unbound, and the condition waits |
| `rule lit3() :- isOdd(3)` | refused at load: "expected OddInt, got Int64" |
| `rule oddSeeds(?n: OddInt) :- seed(?n)` | refused at load: "expected Int64, got OddInt" |
| `rule up(?n: OddInt, ?m) :- Int64.add(?n, 1, ?m)` | refused at load: "expected OddInt, got Int64" |
| `rule viaCheck(?n) :- seed(?n), SortDomain[T = OddInt].check(?n), isOdd(?n)` | refused at load: "expected Int64, got OddInt" |

So the domain can be written today, and its check answers rightly. But the load does not use it:
for the load, `OddInt` and `Int64` are two unrelated types, and no value passes between them, up
or down. With `sort OddInt requires Int64` it is no better: `lit3()` and `oddSeeds(?n)` load and
answer nothing, and the other two are refused.

That is why a hand-written domain is put on a sort with constructors today (`Hue`, `Pair`): the
constructors are the only way a value gets into the sort. Such a sort is a refined type whose base
has no name of its own.

**6. What follows for the open questions.**

- §2.17 and §2.19: decision 22 is taken back. A sort may write its domain, with constructors or
  without. The load runs the sort's check on what the program writes there. `isHue(hb)` and
  `litSame()` are load errors, `litR()` and `litDiff()` load, and `withRed(?c)` needs its written
  check. This is choice 2 of §2.19, stated as one rule.
- §2.18: `isShape(circle(r: 2))` is a load error too: `Shape`'s check refuses the value. One thing
  stays open there: `enum Circle requires Shape` says that every `Circle` is a `Shape`, and
  `Shape`'s written domain says otherwise.
- New work in the load: running a check while loading; reading a refined type's base (point 4).
  And a query must be able to write a check with its bracket (§2.17).
- Not solved: an operation body that builds a value of a refined type from a variable part
  (§2.19, point 5).

**7. How much of it belongs in 060.** Two parts.

- The rule of point 3, for what can be written today (a hand-written domain at a sort with
  constructors): in 060. It replaces the proof list's "a literal, or a construction of proven
  parts" with "a written value on which the load's run of the check holds".
- A refined type over another sort (`OddInt` over `Int64`: points 2a, 2d and 4): a proposal of its
  own, later, as the bridge is. Today's build has none of it.

Recommended: both, in that order.

**Decided** (decision 23). The user, asked whether decision 22 is taken back: "ok,  so - can look
on draft?". I read the "ok" as yes. The draft has the rule in its §3 and §8.


### 2.21 A goal at one sort and a clause at a sort that refines it (decided: way 1, a load error; decision 24)

**1. The program** (`docs/measurements/060-rewrite/refines2.anthill`).

```anthill
sort Figure
end
enum Square requires Figure
  entity square(s: Int64)
end
enum Disc requires Figure
  entity disc(r: Int64)
end

rule isFigure(?f: Figure) :- true

rule kind(?f: Figure, ?k) :- ?k <=> "figure"
rule kind(?q: Square, ?k) :- ?k <=> "square"

rule viaFig(?f: Figure, ?k) :- kind(?f, ?k)
```

`Figure` has no constructors. `Square` refines it: `requires Figure` says that every `Square` is a
`Figure`. `Disc` refines it too. A `Disc` is not a `Square`. Below, `Figure` is *the wider sort*
and `Square` is *the narrower sort*.

"Refines" is the spec's word for it (kernel-language, "Spec refinement"): "A sort that refines
another is a subtype of each instance of it that its `requires` clauses give it", and "What a sort
refines has no constructors". The program has no keyword `refines`: the line that says it is `enum
Square requires Figure`.

The control (measured, `refines2-control.anthill`: the same file, with `enum Square` and no
`requires Figure`): the file does not load, "type mismatch in isFigure._1 (rule-column): expected
Figure, got Square", at `rule q() :- isFigure(square(s: 2))`. With the line, `q()` is true. So the
one line is what lets a `Square` go where a `Figure` is asked for.

| query | answers today (measured) |
|---|---|
| `isFigure(square(s: 2))` | true |
| `kind(square(s: 2), ?k)` | `"figure"`, `"square"` |
| `kind(disc(r: 1), ?k)` | `"figure"` |
| `viaFig(square(s: 2), ?k)` | `"figure"`, `"square"` |
| `viaFig(disc(r: 1), ?k)` | `"figure"` |
| `viaFig(?f, ?k)` | `?f` unbound with `"figure"`; `square(s: ?)` with `"square"` |

Today a test in front of the body of the clause at `Square` gives these answers. It runs when the
program runs, and asks whether the value is a `Square`. Decision 7 removes that test. Decision 17
says that no value is looked at for its type.

**2. What the draft says, and what it leaves out.** The draft's §6: a goal reaches a clause if
their argument types match, and `Int64` matches `Int64` and not `String`. It says nothing of two
sorts of which one refines the other. There are three cases.

*Case 1: the goal knows the narrower sort, and the rule has one clause, at the wider sort.*
`isFigure(square(s: 2))`. The load knows that `square(s: 2)` is a `Square`, and that a `Square` is
a `Figure`. So the value is proven at `Figure`, the goal reaches the clause, and nothing runs
later. This is the rule of §2.9 ("the load … writes the clause's own type in the goal"). The same
holds at a sort with no constructors that another sort provides: over `rule isStream(?s: Stream[T =
Int64]) :- true`, the goal `isStream([1, 2])` is true today (`stream.anthill`), because `List
provides Stream`.

*Case 2: the goal knows the narrower sort, and the rule has a clause at each sort.*
`kind(square(s: 2), ?k)`. Both clauses take a `Square`. Proposed: the goal reaches both, and
answers `"figure"` and `"square"`, as today. In `kind(disc(r: 1), ?k)` the load knows that a
`Disc` is not a `Square`: the goal reaches the first clause only. The load makes both choices.

*Case 3: the goal knows only the wider sort, and a clause is at the narrower sort.* `kind(?f, ?k)`
in `viaFig`. `?f` is a `Figure`. Some `Figure`s are `Square`s and some are not. The load cannot
tell which `?f` is. This is the open case.

**3. Three ways for case 3.**

*Way 1: refused at load.* The load cannot tell whether the clause at `Square` takes `?f`. It
refuses `viaFig`, and names the clause and the check to write. This is what decision 17 does with
`which`. The program then writes the choice itself. Two spellings:

```anthill
-- a. a pattern. Both clauses are at `Figure`; the second asks for the constructor in its body.
rule kindP(?f: Figure, ?k) :- ?k <=> "figure"
rule kindP(?f: Figure, ?k) :- ?f <=> square(s: ?), ?k <=> "square"
rule viaP(?f: Figure, ?k) :- kindP(?f, ?k)

-- b. a written check, and a rule of its own at `Square`.
rule kindSquare(?q: Square, ?k) :- ?k <=> "square"
rule viaC(?f: Figure, ?k) :- ?k <=> "figure"
rule viaC(?f: Figure, ?k) :- SortDomain[T = Square].check(?f), kindSquare(?f, ?k)
```

- Spelling a loads and answers today (measured, `refines3.anthill`): `viaP(square(s: 2), ?k)`
  answers `"figure"` and `"square"`, and `viaP(disc(r: 1), ?k)` answers `"figure"`. A pattern is
  the ordinary match of two terms. It is not a test of a type.
- Spelling b is refused at load today (measured, `refines4.anthill`): "expected a `SortDomain` the
  provisions build at the goal's bracket, `SortDomain[T = Square]`, got no provider answers
  `m.Figure`". So a check at the narrower sort, of a value the load knows at the wider sort, is
  new work.
- Later, the bridge (§2.14) is one goal for it.

*Way 2: the goal reaches only the clauses that its known type proves.* `kind(?f, ?k)` at `Figure`
reaches the clause at `Figure`, and never the clause at `Square`. `viaFig(square(s: 2), ?k)`
answers `"figure"`. The answer `"square"` is lost with no message. And `kind(square(s: 2), ?k)`
still answers both. So one value gets different answers at two goals, by what the load knows
there. Java and C++ choose among overloaded functions this way.

*Way 3: the clause at `Square` tests the value when the program runs.* The answers are today's. It
is a test that nobody wrote, in the callee: what decision 7 removed. And a type is found while the
program runs: what decision 17 refused.

| | `viaFig` loads | `viaFig(square(s: 2), ?k)` | `viaFig(disc(r: 1), ?k)` | one value, the same answers at every goal |
|---|---|---|---|---|
| today (measured) | yes | `"figure"`, `"square"` | `"figure"` | yes |
| way 1 | no: a load error | | | yes |
| way 2 | yes | `"figure"` | `"figure"` | no |
| way 3 | yes | `"figure"`, `"square"` | `"figure"` | yes |

Ways 1 to 3 are reasoned; nothing is built.

**4. With way 1, the three cases are one rule.** For each clause of the rule that a goal calls,
the load asks: does the clause's column take the goal's value? There are three outcomes, as there
are when the load runs a check (decision 23):

| the load finds | what it does | example |
|---|---|---|
| yes: the goal's type is the column's type, or refines it | the goal reaches the clause, and the value is proven | a `Square` at `Figure` |
| no: the two types share no value | the goal does not reach the clause | a `Disc` at `Square`; an `Int64` at `String` |
| it cannot tell: only some values of the goal's type are of the column's type, or the value has no type | a load error; the program writes the choice | a `Figure` at `Square`; `which` |

A variable that no earlier goal binds reaches every clause, as in the draft's §3.

**5. What way 1 costs.**

- A rule that knows only the wider sort cannot call a rule with a clause at the narrower sort. The
  program writes the pattern or the check.
- A new clause at a narrower sort can turn an older caller into a load error.
- The load must know when two sorts share no value. It knows it for two sorts with constructors of
  their own (`Disc`, `Square`). For two sorts with no constructors it does not, and must answer "it
  cannot tell".
- New work: spelling b must load.
- How many rules have clauses at a sort and at a sort that refines it is not counted.

**6. Not a question of the language: how one goal reaches two clauses (case 2).** A goal is one
term with one type for each argument. The load writes one goal for each column type, or it stores
the clause at `Figure` under `Square` too (§2.9). Either way the match is by equality when the
program runs.

**7. Recommended: way 1.** It is decision 17 for a value whose type the load knows only in part.
The same value then gets the same answers at every goal.

**Decided: way 1** (decision 24). The user: "way 1 for point 1". The draft has the rule of point 4
in its §4.


### 2.22 An operation body that builds a value of a sort with a written domain (decided: refused at load for now; a constructor with a proof is proposal 072; decision 25, reading 1)

**1. The program** (`docs/measurements/060-rewrite/pairop.anthill`). `Pair` is the sort of §2.19:
its constructor builds nine pairs, and its written domain lists the six pairs of two different
colours.

```anthill
sort Pair
  entity pair(a: Colour, b: Colour)
  provides anthill.reflect.SortDomain[T = Pair] where
    rule fill(pair(a: ?a, b: ?b))
      :- SortDomain[T = Colour].fill(?a), SortDomain[T = Colour].fill(?b), ?a != ?b
  end
end

rule isPair(?p: Pair) :- true

operation mk(c: Colour) -> Pair = pair(a: red, b: c)       -- depends on c
operation same() -> Pair = pair(a: red, b: red)            -- never in the domain

rule viaMkRed() :- isPair(mk(red))
rule viaMkGreen() :- isPair(mk(green))
rule viaSame() :- isPair(same())

operation second(p: Pair) -> Colour = p.b
rule secondOfMk(?c) :- ?c <=> second(mk(red))
```

`mk(green)` gives `pair(a: red, b: green)`, which is in `Pair`'s domain. `mk(red)` gives `pair(a:
red, b: red)`, which is not.

| query | answers today (measured) |
|---|---|
| the file | loads: both operations are accepted |
| `viaMkGreen()` | true |
| `viaMkRed()` | none |
| `viaSame()` | none |
| `secondOfMk(?c)` | `red` |

- Today a test in front of `isPair`'s body refuses `pair(a: red, b: red)`, when the program runs.
  Decision 7 removes that test.
- Between two operations nothing tests today: `second` takes the result of `mk(red)` as a `Pair`
  and answers `red`.

**2. What the decided rules say.**

- The result of an operation with no effect is proven at its declared type (the draft's §3). So
  after decision 7, `isPair(mk(red))` would hold with no test, of a value that is not a `Pair`.
  The body of the operation must therefore be proven where the operation is loaded.
- The declared result of an operation is a typed position: the body's value is written there. By
  decision 23 the load runs `Pair`'s check on it.
- `same()`: the body has no variable part. The check fails. A load error.
- `mk(c)`: the check waits on `c`. The load cannot tell. In a rule, the clause writes the check
  (`withRedC`, §2.19). An operation body is one expression, and has no place for a goal.

**3. Three ways for `mk`.**

*Way 1: a load error.* In an operation body, the load must prove each value written at a typed
position. Where it cannot tell, it refuses the operation. The value is built by a typed rule
instead (measured today, §2.19): `rule mkPair(?c: Colour, ?p: Pair) :- ?p <=> pair(a: red, b: ?c)`
answers `(green, pair(a: red, b: green))` and `(blue, pair(a: red, b: blue))`. Its column's fill
tests the value after the body.

- No new mechanism. It is decision 23 with nothing added.
- The cost: an operation can pass a `Pair` on and read its fields, but it cannot build one from a
  part that is not a constant. `operation swap(p: Pair) -> Pair = pair(a: p.b, b: p.a)` is
  refused too, though every such value is a `Pair`: the load does not reason about `!=`.
- At a sort with a derived domain nothing changes: a construction of proven parts is proven.

*Way 2: an operation may write the test.* The operation says in its result type that there may be
no value (`-> Option[T = Pair]`), and its body asks the check before it builds. This needs a check
that an operation body can ask, and the load must read that test as the proof for the branch that
follows it. Neither is designed.

*Way 3: the construction tests itself when the operation runs.* Where the load cannot tell, the
construction runs `Pair`'s check, and the operation fails if it does not hold. It is a test that
nobody wrote: what decision 1 and decision 7 removed.

| | `mk` loads | `isPair(mk(green))` | `isPair(mk(red))` | `second(mk(red))` |
|---|---|---|---|---|
| today (measured) | yes | true | none | `red` |
| way 1 | no: a load error | | | |
| way 2 | yes, with the test written and the result `Option[T = Pair]` | the value is `some(…)` | the value is `none` | not a `Pair`: refused at load |
| way 3 | yes | true | the operation fails | the operation fails |

In each of the three ways `same()` is a load error. Ways 1 to 3 are reasoned; nothing is built.

**4. Recommended: way 1 now.** It needs nothing new. Way 2 belongs with the later proposal for a
refined type over another sort (§2.20). There the pairs the constructor builds and the pairs of two
different colours are two sorts with two names, and an operation can build the first and test for
the second.

**5. Decided** (decision 25). The user, 2026-12-20: "Hmm,  custom SortDomain. should mean
constructor with proof.   I.e.  shpuld be something lile. entity pair(a: Colour, b: Colour)
requires a != b .   But this is not implemented yet.   We can now refise,  and add to
implementation ticket of propsoal 072". So: `mk` is refused at load for now (way 1). The lasting
answer is a constructor that carries its condition, which is proposal 072.

**6. What proposal 072 says** (read, not run: `docs/proposals/072-constructor-contracts.md` is a
draft, and nothing of it is built). An entity declaration may carry `requires` and `ensures`. Its
own example is `entity positive(n: Int64) requires gt(n, 0)`. For `Pair`, in the user's spelling:

```anthill
sort Pair
  entity pair(a: Colour, b: Colour)
    requires a != b
end
```

- 072 §2: "At a construction call in an operation body, the precondition is proved from what the
  caller knows … An unproved precondition is a load error." So under 072 `mk` as written is
  refused too. It loads once the operation states the condition for its own callers, as 072's
  `operation half_of(b: Int64) -> Int64 requires gt(b, 0)` does: `operation mk(c: Colour) -> Pair
  requires red != c = pair(a: red, b: c)`. This is way 2 with a proof at load in place of a test
  when the program runs.
- 072 §2: "What was required is kept": an operation that takes a `Pair` apart knows that its two
  colours differ.
- 072 §2, in a clause: "a ground refutation is a load error … an undetermined precondition
  floats". The 060 rewrite says another thing there: a value the load cannot prove goes to a typed
  position only after a written check (decision 23). The two must be made one when 072 is built.
- 072 §5: "A term built by unification during resolution is not checked." In the 060 rewrite such
  a value is tested where it passes a typed column's fill or a written check, if the sort's domain
  reads the constructor's `requires`.

**7. What was added to 072's ticket** (WI-20261017-WPBXQ, as feedback, 2026-12-20).

1. The `SortDomain` that the load derives for a sort reads its entities' `requires`: `fill` gives
   the values the constructors build that meet the condition, and `check` tests it. `entity pair(a:
   Colour, b: Colour) requires a != b` then has the six pairs that the hand-written block lists
   today.
2. 072 §2's proof at a construction call is what lets an operation body build such a value. Until
   it is built, the 060 rewrite refuses `mk` at load.
3. To settle: "floats" in a clause (072 §2), or a written check (decision 23).
4. 072 §5's open path is tested at a typed column's fill or a written check, once 1 holds.
5. To settle: whether a sort whose entity carries `requires` may also write a `SortDomain` block
   by hand.

**8. Open: the hand-written block until 072 is built.** "We can now refuse" reads two ways.

*Reading 1 (taken for now): only the operation is refused.* `Pair` still writes its domain by
hand, as decision 23 says. `mk` is a load error.

*Reading 2: the hand-written domain at a sort with constructors is refused too, until 072 is
built.* `Pair`'s block is a load error. `Pair` then has the nine pairs its constructor builds, and
`mk` loads. The six pairs are a rule over the sort (measured today over `Duo`, §2.19: `rule
distinct(?d: Duo) :- ?d <=> duo(a: ?a, b: ?b), ?a != ?b` answers six). This is decision 22 again,
which the user took back ("we need ability to write SortDomain").

| | `Pair`'s hand-written block | `isPair(pair(a: red, b: red))` | `operation mk` | the six pairs |
|---|---|---|---|---|
| today (measured) | loads | none | loads | `isPair(?p)` lists them |
| reading 1 | loads | a load error | a load error | `isPair(?p)` lists them |
| reading 2 | a load error | true: `Pair` has nine values | loads | a rule over the sort |
| once 072 is built | `requires a != b` on the entity | a load error | loads where `red != c` is proved | derived from the constructor and its `requires` |

Reading 2 costs more now: 17 test files write such a block, and 077 §1 and §9 describe it. Reading
1 changes nothing that is built. Recommended: reading 1.

**Decided: reading 1** (the user, 2026-12-20: "reading 1"). Until 072 is built, a sort with
constructors may write its domain by hand, and only the operation is refused. How the hand-written
block and an entity's `requires` become one is settled when 072 is built (point 7, items 3 and 5).


### 2.23 The user's notes on the draft (2026-12-20)

**1. `lenT`.** The user: "btw,  lenT we can write as rule lenT(l: List, n: Int64) :-
List.length(l,n)". Measured today (`lent.anthill`): it loads; `lenT([1, 2], ?n)` answers `2`,
`lenT(["a"], ?n)` answers `1`, `lenT(5, ?n)` is refused ("expected List[T = ?T], got Int64"), and
`lenT(?l, ?n)` is refused at the query ("the type of `lenT`'s column `_1` is left open at this
goal"). The draft's §2 has this spelling now.

It also corrects a slip of mine. The draft had `rule lenT[E](?l: List[T = E], ?n) :-
List.length(?l, ?n)`, with `?n` untyped. `?n` is passed at the result of `List.length`, a typed
position, so the draft's own rule (§2) refuses it. The same slip was in four more examples: `rule
q(?y) :- p(5, ?y)`, `which` and `whichC` (`?y`), `viaN` (`?y`), and `cmp` (`?c`). Each column that
reaches a typed position is typed now. Measured today (`typedy.anthill`): `q(?y)` answers `"Int"`,
`whichC(?v, ?y)` answers `(5, "Int")` and `("a", "String")`, `cmp[A = Int64](1, 2, ?c)` answers
`-1`.

**2. Where the spelling with no `?` is written.** The user: "Also,  where is written,  that for
typed rule we can us 'var'. instead '?var' ?". Three places: kernel-language §5.3, "The parameter
form (proposal 060 §2.1)" ("In the head of the predicate a rule DEFINES, `name: Type` introduces a
typed clause variable with no `?` sigil"); the present proposal 060, §2.1; the draft's §1, "A
second spelling". It is built.

**3. Type arguments by position.** The user: "in viaSrcChecked better used positional type
arguments". Measured today (`positional.anthill`, `positional-provides.anthill`):
`SortDomain[List[Int64]].check(?l)`, a column `?l: List[Int64]`, `provides SortDomain[Pair] where`
and `SortDomain[Colour].fill(?a)` all load and answer as the named forms do. Every example of the
draft writes its type arguments by position now.

A requirement goal by position (`req/`): `require WeakOrd[A]` and a bare `WeakOrd[A]` load today
and answer; `requires WeakOrd[A]`, 079's keyword, is refused today ("`requires WeakOrd[A]` is no
longer written"), as the draft's status line says: §7 is built with the keyword `require`.

**4. Why `own` is refused.** The user: "I can'tunderstand, why rule own refused at load ?". The
example did not show it: `src` gave only `[1, 2]`, so nothing looked wrong. `src` gives two values
now (`own2.anthill`):

```anthill
rule isInts(?l: List[Int64]) :- true
rule src(?l) :- ?l <=> [1, 2]
rule src(?l) :- ?l <=> "junk"

rule own(?l: List[Int64]) :- src(?l), isInts(?l)
```

In the query `own(?l)`, `?l` is unbound when the body starts. `src` gives it `[1, 2]`, and then
`"junk"`. `isInts` is then passed `"junk"`. `own`'s fill tests `?l`, but after the whole body.
Measured today: `own(?l)` answers `[1, 2]` only, because a test in front of `isInts`'s body
refuses `"junk"`. That test is the one decision 7 removes. With it gone, the load must refuse
`own` (decision 20).

The user then: "then it should be full example?", and, when the draft showed the example: "I see,
now shown". The draft's block also has the rule that loads, `ownC`, with the check written.
Measured today (`own2.anthill`): `ownC(?l)` answers `[1, 2]`, and `ownC([1, 2])` is true.

**5. Chapter 4 was not understandable.** The user: "I can't understand chapter 4", "What mean -
the load finds ?", "What mean es,  ni" (yes, no), "What meaning of  "The load cannot tell: the
value has no type."?". The chapter stated the choice of a clause as a question the load asks, with
the answers "yes", "no" and "it cannot tell". It is rewritten with one goal and two clauses in a
table ("the same type: the goal uses clause 1", "an `Int64` is never a `String`: the goal skips
clause 2"), then the three cases in plain words, then the two examples of the third case. "Load",
"at load", "refused at load" and "known at load" are defined in `docs/terms.md` now.

Then: "I can't understand -- 4 starts with example.  But why we have this example ?   If 4  needed
fpor specifiying a for rule,  lets formulate this rule.   Example without understanding - why it
needed,  is hard to read", and on the second case: "why skip ?  what it mean - assume false?". So
the chapter starts with what it is for and with its rule now, and the example comes after. "Skips"
is replaced: a clause *applies* to a goal or *does not apply*. A clause that does not apply gives
the goal no answer, as a head that does not match gives none (`fact colour(red)` and the goal
`colour(blue)`). The goal is not false by that: another clause may answer it.

**6. A goal that no clause applies to** (found while answering; not decided). Measured today
(`typedy.anthill`): `p(true, ?y)` answers nothing, with `p` at `Int64` and at `String`. Where all
clauses of a rule have one type at the column, today a goal of another type is a load error
(`bigU("a")`: "type mismatch in bigU._1 (rule-column): expected Int64, got String", §2.15). Whether
the new rule refuses `p(true, ?y)` at load, or gives it no answer, is open. It is point 3a of the
draft's §10.


### 2.24 A shorter spelling of a written check (asked 2026-12-20; not decided)

The user: "also, write SortDomain[T].check(x). is long.   Propose more light syntax variant for
narrowing". Then: "It can be synonym, i.e.  we can write relation which will route to
SortedDomain[X].check", and "(It can be synonim - its about light syntax for SortDomain)".

**The words.** *Narrowing*: a value comes from a place with no type, or with a wider type. The
program tests it. After the test the load knows its type. *Synonym*: a second spelling that means
exactly `SortDomain[T].check(…)`. Every spelling below is a synonym in that sense. None adds a
mechanism.

**1. The program, with the long spelling** (`docs/measurements/060-rewrite/narrow/a-long.anthill`,
the whole file):

```anthill
namespace m
  import anthill.prelude.{Int64, List, String}
  import anthill.reflect.{SortDomain}

  rule isInts(?l: List[Int64]) :- true

  rule src(?l) :- ?l <=> [1, 2]
  rule src(?l) :- ?l <=> "junk"

  rule via() :- src(?l), SortDomain[List[Int64]].check(?l), isInts(?l)
  rule got(?l) :- src(?l), SortDomain[List[Int64]].check(?l)
end
```

Measured today: `via()` is true, and `got(?l)` answers `[1, 2]`. The files `b-…` to `j-…` in the
same directory are this program with the check spelled another way. Their answers are in
`narrow/today.txt`.

**2. Way A: the synonym is a relation.** The program, or the standard library, writes a relation
with a short name that routes to the check. Six ways to write it, measured today:

| the synonym | the goal | today |
|---|---|---|
| `rule intList(?x) :- SortDomain[List[Int64]].check(?x)`: one written type, an untyped column | `intList(?l)` | loads; `via()` true; `got(?l)` answers `[1, 2]` |
| `rule isA[T](?x: T) :- true`: any type, a typed column, whose fill tests | `isA[List[Int64]](?l)` | loads; the same answers |
| `rule isA[T](?x) :- SortDomain[T].check(?x)`: any type, an untyped column | `isA[List[Int64]](?l)` | refused at load: "a sort's type bracket on `anthill.reflect.SortDomain.check` in a rule body is not read" |
| the same, the domain written as a requirement: `rule isA[T](?x) :- SortDomain[T], SortDomain.check(?x)` | `isA[List[Int64]](?l)` | refused at load: "rule type-variable `T` is the type of no head column" |
| the check's own short name, after `import anthill.reflect.SortDomain.{check}` | `check[List[Int64]](?l)` | refused at load: "a goal at a requirement is written positionally, with no bracket" |
| a rewrite equation: `rule intList(?x) <=> SortDomain[List[Int64]].check(?x) @[simp]` | `intList(?l)` | refused at load: "`@[simp]` rewrites a VALUE, and a goal is MATCHED rather than rewritten" |

So today a relation can stand for the check in two of these ways.

**3. What the decided rules do with those two** (reasoned from decisions 7 and 8; not built). Both
run the check. The question is what the load knows after the goal.

- `rule isA[T](?x: T) :- true`. Its column is typed. By decision 7 the caller proves a bound value
  before it passes it. `?l` comes from `src`, and nothing proves it. So the goal
  `isA[List[Int64]](?l)` is refused at load, as `isInts(?l)` is. The relation cannot take the
  value it is meant to test.
- `rule intList(?x) :- SortDomain[List[Int64]].check(?x)`. Its column has no written type. By
  decision 8 it has no type. So it takes `?l`. But a value that comes out of an untyped column has
  no proof (the draft's §2). After `intList(?l)` the load knows nothing of `?l`, and `isInts(?l)`
  is refused.

So under the decided rules a relation runs the check, and the load learns nothing from it. Way A
needs one of two additions:

- **A1. One name the load knows.** The standard library declares one short relation, for example
  `is[T](?x)`. The load reads a goal of it as it reads `SortDomain[T].check(?x)`. The cost: one
  more name known to the load. A program cannot write a synonym of its own.
- **A2. The load reads the body of the called rule.** The rule: "if every clause of a rule tests
  its column as `T`, a goal of that rule proves `T` to the caller". Then `intList` works, and so
  does any relation a program writes. The cost: an untyped column then has a type that the load
  finds in the body, for the value that comes out. Decision 8 turned that down for `anyColour`
  ("reading B": an untyped rule's column has no type). And a rule would load or not by what stands
  in the body of another rule, and not by that rule's head.

**4. Way B: the synonym is the type on the variable, at the goal.** `src(?l: List[Int64])`.

A query reads this spelling today. The spec (`docs/kernel-language.md` §5.3, line 3101): "A typed
variable in a query reads as one in a rule head: `account(?id, ?o, ?b: Int64)` checks `?b`".
Measured today, as queries over the program of point 1:

| query | answers |
|---|---|
| `src(?l)` | `[1, 2]` and `"junk"` |
| `src(?l: List[Int64])` | `[1, 2]` |
| `src(?l: String)` | `"junk"` |
| `src(?l: Int64)` | none |

A rule body does not read it today. `rule via() :- src(?l: List[Int64]), isInts(?l)` is refused at
load: "rule-body term `typed_var` names nothing". So the spelling parses. It has a meaning in a
query, and none in a rule body.

Way B: a rule body reads it too. The rule:

> In a rule body, a variable at a goal's argument may carry a type: `g(?x: T)`. The value of `?x`
> is tested as a `T` as soon as `?x` has a value. From that goal on, the load knows `?x` as a `T`.

It means the check, at one of two places:

| the goal | where `?x` gets its value | it means |
|---|---|---|
| `src(?l: List[Int64])` | from this goal | `src(?l), SortDomain[List[Int64]].check(?l)`: the goal, then the test |
| `p(?v: Int64, ?y)` | from an earlier goal | `SortDomain[Int64].check(?v), p(?v, ?y)`: the test, then the goal |

In a body the type only tests. It gives no values: only a column of a rule head lists (decision 3).
A query lists too, today, where the goal gives the variable no value: point 8. So this sentence is
a choice, and point 9 asks it.

What it keeps and what it costs:

- No new name and no new sign. It is the notation of the rule head, and of a query.
- A query and a rule body read one spelling alike. Today they do not.
- No rule about bodies, so decision 8 stays as it is.
- `SortDomain[T].check(…)` stays as the long form. A value that is no variable needs it:
  `SortDomain[Pair].check(pair(a: red, b: ?c))`.
- Nothing of it is built for a rule body.

**5. The three at one place.**

```anthill
rule via() :- src(?l), SortDomain[List[Int64]].check(?l), isInts(?l)     -- now
rule via() :- src(?l), is[List[Int64]](?l), isInts(?l)                   -- way A, a relation
rule via() :- src(?l: List[Int64]), isInts(?l)                           -- way B, the type on the variable
```

The draft's rules, in way B:

```anthill
rule viaSrcChecked() :- src(?l: List[Int64]), isInts(?l)

rule whichC(?v, ?y: String) :- seed(?v: Int64), p(?v, ?y)
rule whichC(?v, ?y: String) :- seed(?v: String), p(?v, ?y)

rule intsC(?v) :- seed(?v: Int64), isInt(?v)
```

**6. Two more spellings, tried and not proposed.**

| the spelling | today | why not |
|---|---|---|
| `src(?l), ?l: List[Int64]`: the type as a goal of its own | a syntax error | it needs a change of the grammar; way B covers its uses with none |
| `src(?l), List[Int64](?l)`: the type written as a relation | refused: "`List(…)` is an application, and `List` names no constructor, predicate or operation to apply" | it reads as a constructor, or as a fact of an entity |

**7. The question, as first asked (2026-12-20).** Which is the short spelling of a written check: way B (the type on the
variable, `src(?l: List[Int64])`), way A1 (one relation of the standard library, `is[List[Int64]](?l)`),
or way A2 (any relation a program writes, with the load reading rule bodies, which changes
decision 8)? My recommendation is way B: it is the shortest, it adds no name, and a query reads it
already. Way A1 can stand beside it, but then one test has three spellings.

**8. What a query runs at `?x: A`, today.** The user, 2026-12-21: "is query call check when
reading (x: A) ?". Measured (`narrow/k-query.anthill`, the whole file):

```anthill
namespace m
  import anthill.prelude.{Int64, String}
  import anthill.reflect.{SortDomain}

  sort Colour
    entity red
    entity green
    entity blue
    provides SortDomain[Colour] where
      rule fill(red) :- true
      rule fill(green) :- true
    end
  end

  fact palette(red)
  fact palette(blue)
  fact palette(5)

  rule anyOf(?c) :- true

  rule byCheck(?x) :- palette(?x), SortDomain[Colour].check(?x)
  rule byFill(?x) :- palette(?x), SortDomain[Colour].fill(?x)
  rule checkAlone(?x) :- SortDomain[Colour].check(?x)
  rule fillAlone(?x) :- SortDomain[Colour].fill(?x)

  rule byHead(?x: Colour) :- palette(?x)
  rule headAlone(?x: Colour) :- true
end
```

`Colour` writes its domain by hand and lists `red` and `green`. So `blue` is built by a constructor
of `Colour`, and is not in its domain.

*Where the goal gives the variable a value* (`palette` gives `red`, `blue` and `5`):

| the query | what tests | answers |
|---|---|---|
| `palette(?x)` | nothing | `red`, `blue`, `5` |
| `palette(?x: Colour)` | the type on the variable, in the query | `red` |
| `byCheck(?x)` | a written `check` | `red` |
| `byFill(?x)` | a written `fill` | `red` |
| `byHead(?x)` | the type in a rule head | `red` |

All four agree. `blue` is refused by each, so the test is the written domain's, and not the
constructors'.

*Where the goal gives the variable no value* (`anyOf` binds nothing):

| the query | what runs | answers |
|---|---|---|
| `anyOf(?c: Colour)` | the type on the variable, in the query | `red`, `green`: it lists |
| `fillAlone(?x)` | a written `fill` | `red`, `green`: it lists |
| `headAlone(?x)` | the type in a rule head | `red`, `green`: it lists |
| `checkAlone(?x)` | a written `check` | one answer with `?x` unbound and the check still waiting |

So the answer is no. A query reads `?x: A` as a rule head reads it, which is what the spec says
("A typed variable in a query reads as one in a rule head"). It tests a value the goal gave, and it
lists `A`'s values where the goal gave none. That is what `fill` does. `check` only tests, and
waits where there is no value.

One more line, at a type whose fill lists nothing: `anyOf(?c: Int64)` answers `?c` unbound, with
the goals `__domain_guard(?_, Int64), domain(?_, Int64)` waiting. Those are the rule head's old
test (077 removes them after its step 6e), and not `check`. Which goal tests a value that is given
cannot be read from the answers: `check` and `fill` answer alike there.

**9. What that changes for way B, and the question as it stands.** Point 4 says way B "means the
check". That holds where the goal gives the variable a value, which is the narrowing case: all
readings answer alike there. It differs from today's query where the goal gives no value. So way B
has two readings for a rule body:

| | the goal gives `?x` a value | the goal gives `?x` no value |
|---|---|---|
| **B1: the type tests.** `g(?x: T)` means the check | the value is tested | `?x` stays unbound; it is tested when a later goal gives it a value |
| **B2: the type tests and lists, as in a query and in a rule head.** `g(?x: T)` means the fill | the value is tested | `?x` gets each value of `T`, one answer per value |

What speaks for B1: it is the synonym of `SortDomain[T].check(?x)` that was asked for, and nothing
else. A goal in the middle of a body never starts to list a type. A query keeps listing, because
its variables are the columns of its answer, as a rule head's are: listing belongs to a column,
and testing to the place where the type is written.

What speaks for B2: `?x: T` then has one meaning in a query, in a rule head and in a rule body.

My recommendation is way B with reading B1. (Taken back in point 10.)

The question: which short spelling of a written check — way B1, way B2, way A1 (one relation of
the standard library, `is[List[Int64]](?l)`), or way A2 (any relation a program writes, with the
load reading rule bodies)?

**10. One reading for a rule body and a query (the user's remark, 2026-12-21).** The user: "So we
will have two different typing in ordinary rule and query?". With B1, yes: `anyOf(?c: Colour)`
would list `red` and `green` as a query, and would wait as a goal of a rule body. One spelling
would have two meanings. That breaks the rule that a rule and a query are typed alike (the user's
standing rule: one typing for every entry). So B1 is taken back.

One reading for both is B2. A rule body reads `?x: T` at a goal exactly as a query reads it today.
The rule, stated once for every place where the spelling stands:

> `?x: T` says that `?x` is a `T`. The value of `?x` is tested as a `T`. If nothing gives `?x` a
> value, `?x` gets each value of `T`. Where it is written decides only when:
>
> - in a rule head: after the body;
> - at a goal, in a rule body or in a query: at that goal. A value that `?x` already has is tested
>   before the goal runs. A value that the goal gives is tested after it. If the goal gives none,
>   `?x` then gets each value of `T`. From that goal on, the load knows `?x` as a `T`.

It is the `fill` of `T` (test a value, or list), placed at the goal. Examples, over the program of
point 8. The first two are measured today as queries. As goals of a rule body they are not built:

| the goal | what happens | answers |
|---|---|---|
| `palette(?x: Colour)` | `palette` gives `red`, `blue`, `5`; each is tested | `red` |
| `anyOf(?c: Colour)` | `anyOf` gives no value; `?c` gets each value of `Colour` | `red`, `green` |
| `seed(?v), p(?v: Int64, ?y)` | `?v` has a value already; it is tested, then `p` runs | (the draft's `whichC`) |

What stays as it is:

- A query's answers. The two measured queries above are the rule's first two examples.
- The long form. A program that wants a test and never a listing writes
  `SortDomain[T].check(?x)`.
- A type with too many values to list, such as `Int64`: its fill lists nothing, so there the type
  only tests, in a query and in a rule body alike.

What changes:

- A rule body reads the spelling. Today it is refused ("rule-body term `typed_var` names nothing").
- The spec's sentence "A typed variable in a query reads as one in a rule head" becomes "… as one
  at a goal of a rule body". For a query of one goal nothing differs. For a query of two goals it
  differs under the new rules only: `src(?l: List[Int64]), isInts(?l)` is tested at `src`, as in a
  rule body. Read as a rule head's type it would be the refused rule `own` (decision 20). Reasoned,
  not measured.

The question as it stands: shall a rule body read `?x: T` at a goal exactly as a query reads it
(way B2)? The other ways are A1 (one relation of the standard library, `is[List[Int64]](?l)`) and
A2 (any relation a program writes, with the load reading rule bodies). My recommendation is B2.

**11. What "the load reads the body of the called rule" means (way A2).** The user, 2026-12-21: "I
can't understand A2 --  The load reads the body of the called rule.   Usually it not reads ?". The
sentence was unclear. The load reads every body, to type the rule that the body belongs to. The
question is another one: when the load types a rule, what does it use of the rules that this rule
calls? Only their heads, or also what stands in their bodies?

The program:

```anthill
rule isInts(?l: List[Int64]) :- true

rule src(?l) :- ?l <=> [1, 2]
rule src(?l) :- ?l <=> "junk"

rule intList(?x) :- SortDomain[List[Int64]].check(?x)       -- the synonym; its head writes no type

rule via() :- src(?l), intList(?l), isInts(?l)              -- the caller
```

The load types `via`. At the goal `isInts(?l)` it must know whether `?l` is proven a `List[Int64]`.

| step in `via` | using the heads only | using the body of `intList` too (way A2) |
|---|---|---|
| `src(?l)` | the head is `src(?l)`, with no written type: `?l` has no type | the same |
| `intList(?l)` | the head is `intList(?x)`, with no written type: `?l` still has no type | the body checks `?x` as a `List[Int64]`: after this goal `?l` is a `List[Int64]` |
| `isInts(?l)` | nothing proves `?l`: `via` is refused at load | `?l` is proven: `via` loads |

*What today's build does: it uses the body.* Measured (`narrow/l-body-read.anthill`):

```anthill
rule intList(?x) :- SortDomain[List[Int64]].check(?x)
rule bad() :- intList("a")
```

It is refused at load: "type mismatch in intList._1 (rule-column): expected List[T = Int64], got
String". The head of `intList` writes no type. The load found `List[Int64]` in the body, and holds
the caller to it. The control (`narrow/m-body-read-control.anthill`, `rule intList(?x) :- true`):
it loads, and `bad()` is true.

*What the rewrite decided: only the head counts.* Decision 8, taken on `anyColour`: a column with
no written type has no type. So under the new rules `bad` loads, and `bad()` has no answer: the
check fails when it runs. And `via` above is refused, by the first column of the table.

*What way A2 would be.* It brings a part of today's reading back: a goal proves, for the caller,
what the body of the called rule tests. It is less than today's build does: the caller may still
pass any value, and `bad` still loads. The cost is the one decision 8 was taken against: whether
`via` loads then depends on a line inside `intList`, which the head of `intList` does not show.

**12. The load types rule bodies today (proposal 068 is built).** The user, 2026-12-21: "So,
loader does not types bodies now ?  It should type in 068 proposal, but not implemented.  068
proposal have implemetation ticket." The words "using the heads only" in point 11 were misleading.
Two things are to be told apart:

| | today | under the new 060 |
|---|---|---|
| the load types each rule's own body: its variables, its goals, its operation calls | yes: 068 §3, built | yes; the proof rule of the draft's §3 is this typing |
| a column with no written type gets a type found in its rule's body, and the rules that call it are held to that type | yes (measured in point 11: `intList("a")` is refused) | no: decision 8 |

Read in the repository, 2026-12-21: proposal 068's five tickets of its "Tracked by" line are all
delivered — WI-20260926-ACG10, -CYNPE, -K4JGC, -DSEXA, and WI-20260926-7D48J "one typing of a rule
clause" (delivered 2026-11-05). Of the tickets tagged `proposal-068`, 34 are delivered, 13 are open
(smaller findings) and 2 are rejected. The proposal file still says "Status: Draft".

**13. Why `rule isA[T](?x) :- SortDomain[T].check(?x)` is refused today.** The user, 2026-12-21:
"Why rule `rule isA[T](?x) :- SortDomain[T].check(?x)` is refused at load today ?". In one
sentence: `T` is the rule's own type parameter, and today a rule's own type parameter must be the
type of one of its head columns; `?x` has no type, so no column carries `T`. Two rules of today's
build say it, one after the other.

*First, as written* (`narrow/c-syn.anthill`): "a sort's type bracket on
`anthill.reflect.SortDomain.check` in a rule body is not read … or, written without the bracket,
through a requirement the clause states". `T` is not known when the rule is loaded: each goal that
cites `isA` fixes it. So the rule takes the domain from its caller. It states it as a requirement
and writes the check with no bracket (kernel-language §5.3, line 3207: "Under the guard
`SortDomain[T = B]`, the bare `SortDomain.check(?x)` proves it too"):

```anthill
rule isA[T](?x) :- SortDomain[T], SortDomain.check(?x)
```

*Second, written that way* (`narrow/c2-syn-req.anthill`): "rule type-variable `T` is the type of no
head column …, so its guard requires a spec at a type no value of the clause has; write it in a
column's type (`?x: T`, `?l: List[T = T]`)". The spec's words (§5.3, line 4223): "Suppose no column
of the clause carries the parameter and no guard bounds it. Then such a goal is refused, because no
citation passes a `SortDomain` there." The restriction comes from proposal 060.1 (§9, item 1), and
the last step of S3b kept it (2026-12-19).

What loads today, measured:

| the relation | the goal | today |
|---|---|---|
| `rule isA[T](?x: T) :- true`: the column carries `T` | `isA[List[Int64]](?l)` | loads; `via()` true; `got(?l)` answers `[1, 2]` |
| `sort Is[T]` with `rule a(?x) :- SortDomain[T].check(?x)`: `T` is the sort's parameter, not the rule's (`narrow/n-sort-member.anthill`) | `Is[List[Int64]].a(?l)` | loads; `via()` true; `got(?l)` answers `[1, 2]` |

So a relation that takes any value and checks it at a type its caller names can be written today,
as a rule of a sort. What is refused is a rule's own parameter that only the citation's bracket
names.

Under the new rules that does not help way A by itself. The column of `Is[T].a` has no written
type. So the load learns nothing from the goal `Is[List[Int64]].a(?l)` (decision 8), as with
`intList` in point 3. Way A still needs A1 or A2.


### 2.25 One variable with two types, and `narrow` (the user's proposal, 2026-12-21; `narrow` decided, decision 31; a written check is no proof, decision 35, §2.31; the sign `?:` is dropped, decision 36, §2.33)

The user:

> Maybe its ok, because now ?x  looks untyped in head,  but typed in body, and it is unclear how it
> have two types.  I.e. : `rule r(?x) :- SortDomain[Int].check(x), p1(x) ;  SortDomain[String].check(x), p2(x).`
> Is this possible?  looks like typing should be type each body segment ?
> How it works now?   Or now it not works, because we infer type of x from SortDomain,  and now we
> does not see error, because we have no explicit SortDomain[T].check calls?
> We can have something like `narrow[A](?x,?y:A) :- SortDomain[A].check(?x) <=> ?y`
> Yet one issue -- SortDomain[A] now work, because we thread SortDomain[ComplexType[TP1,TP2]] via
> type-parameters.    Will this work without explicit require SortDomain[A] ,,,  yes

Then: "We can have `?:`  shortcut, or   ` ?x  ?: A`  for check."

**1. Is the example possible today? Measured** (`docs/measurements/060-rewrite/twotypes/`). Every
program has these lines:

```anthill
fact seed(5)
fact seed("a")

rule p1(?n: Int64) :- true
rule p2(?s: String) :- true
```

and one of three shapes of `r`:

| the shape of `r` | today |
|---|---|
| two clauses: `rule r(?x) :- SortDomain[Int64].check(?x), p1(?x)` and `rule r(?x) :- SortDomain[String].check(?x), p2(?x)` | loads; `r(5)` true, `r("a")` true, `r(true)` no answer |
| one body with a disjunction: `rule r(?x) :- or(and(SortDomain[Int64].check(?x), p1(?x)), and(SortDomain[String].check(?x), p2(?x)))` (with `import anthill.kernel.{or, and}`; a body has no `;`) | loads; the same answers |
| one body, both checks one after the other: `rule r(?x) :- SortDomain[Int64].check(?x), p1(?x), SortDomain[String].check(?x), p2(?x)` | refused at load: "expected consistent variable types, got contradictory variable types" |

**2. How today's build types it.** A variable has ONE type in a clause, and one in each side of an
`or`. The load finds it from the whole of that clause or side: here, from the check. So in the
first clause `?x` is an `Int64` everywhere, in the head too, though the head does not write it. It
is not "untyped, then typed". Two clauses, or two sides of an `or`, are typed apart, so `?x` is an
`Int64` in one and a `String` in the other. The user's guess is what is built: each segment is
typed on its own. Two checks at two types in one segment contradict each other, and that is the
error of the third line.

That found type is also what today's build holds callers to (§2.24, point 11: `intList("a")` is
refused). Decision 8 removes that part.

**3. What the draft says, and where it differs.** The draft's §3 reads a body goal by goal: a
value is proven if it was "tested by a written check before the call". So before the check the
load knows nothing of `?x`, and after it `?x` is an `Int64`. That is the "two types of one
variable" the user sees. It is my wording for the new rules, and not what is built.

The order matters under the new rules because the callee tests nothing any more:

```anthill
rule via() :- src(?l), isInts(?l), SortDomain[List[Int64]].check(?l)     -- the check comes too late
```

With one type for `?l` in the whole clause, this would load, and `isInts` would run with `"junk"`.
So a check on the same variable needs a "before" and an "after".

**4. `narrow`: the checked value goes to a second, typed variable.** The user's relation:

```anthill
rule narrow[A](?x, ?y: A) :- ?y <=> ?x
```

Its first column has no type, so it takes any value. Its second column is typed, so its fill tests
the value that the body gave it (decision 4).

```anthill
rule r(?x) :- narrow[Int64](?x, ?n), p1(?n)
rule r(?x) :- narrow[String](?x, ?s), p2(?s)

rule got(?n) :- seed(?v), narrow[Int64](?v, ?n)
```

Measured today:

| the form of `narrow` | today |
|---|---|
| `rule narrow[A](?x, ?y: A) :- ?y <=> ?x` | loads; `r(5)` true, `r("a")` true, `r(true)` no answer; `got(?n)` answers `5` |
| `rule narrow[A](?x, ?y: A) :- SortDomain[A], SortDomain.check(?x), ?y <=> ?x` | loads; the same answers |
| `rule narrow[A](?x, ?y: A) :- SortDomain[A].check(?x), ?y <=> ?x` (the bracket at the rule's own parameter) | refused at load, by the first rule of §2.24, point 13 |

*Under the decided rules it needs nothing new* (reasoned, not built):

- In `narrow[Int64](?v, ?n)`, `?v` stands at an untyped column: no proof is asked for.
- `?n` is unbound, and stands at a typed column. After the goal it is proven an `Int64`, by the
  rule the draft has already: "a value an earlier goal gives at a typed column of the same type".
- The load uses only the head of `narrow`. So decision 8 stays as it is. This is way A of §2.24
  with neither addition: no name known to the load (A1), and no reading of bodies (A2).

*Each variable has one type in the whole clause:* `?x` has none, and `?n` is an `Int64`. Nothing is
"untyped, then typed", and no order of goals can make it unsound: a typed variable gets a value
only from a typed column.

*Corrected 2026-12-21.* The last sentence was reasoned, and measured it is wrong for one order of
the goals: a call of an operation written in front of the goal that gives `?v` (§2.27, point 5).

*The domain needs no written requirement* (the user's last point: "yes"). Measured
(`twotypes/g-narrow-built-type.anthill`): `narrow[List[Int64]](?l, ?m)` answers `[1, 2]`. Through
another rule's parameter, `rule listOf[E](?l, ?m: List[E]) :- narrow[List[E]](?l, ?m)`:
`listOf[Int64](?l, ?m)` answers `[1, 2]` and `listOf[String](?l, ?m)` answers `["a"]`. The typed
column brings the domain of `A`, and the domain of `List[E]` is built of the domain of `E` that
`listOf`'s citation passes.

The user, on that: "We should check something like narrow[Pair[A,B]], not narrow{String]". Measured
(`twotypes/i-narrow-pair.anthill`), at a sort with two type parameters, cited at types built of
another rule's own parameters:

```anthill
sort Pair[A, B]
  entity pair(a: A, b: B)
end

fact stuff(pair(a: 1, b: "x"))
fact stuff(pair(a: "y", b: 2))
fact stuff(pair(a: 3, b: 4))
fact stuff(pair(a: [1, 2], b: "z"))
fact stuff(pair(a: ["q"], b: "z"))
fact stuff("junk")
fact stuff(5)

rule narrow[T](?x, ?y: T) :- ?y <=> ?x

rule pairOf[A, B](?v, ?p: Pair[A, B]) :- narrow[Pair[A, B]](?v, ?p)
rule deep[A, B](?v, ?p: Pair[List[A], B]) :- narrow[Pair[List[A], B]](?v, ?p)
rule same[X](?v, ?p: Pair[X, X]) :- pairOf[X, X](?v, ?p)
```

| the rule | the goal that narrows | answers |
|---|---|---|
| `rule gotWritten(?p) :- stuff(?v), narrow[Pair[Int64, String]](?v, ?p)` | at a written type | `pair(a: 1, b: "x")` |
| `rule gotIS(?p) :- stuff(?v), pairOf[Int64, String](?v, ?p)` | `narrow[Pair[A, B]]`, with `A`, `B` fixed by `pairOf`'s citation | `pair(a: 1, b: "x")` |
| `rule gotSI(?p) :- stuff(?v), pairOf[String, Int64](?v, ?p)` | the same | `pair(a: "y", b: 2)` |
| `rule gotII(?p) :- stuff(?v), pairOf[Int64, Int64](?v, ?p)` | the same | `pair(a: 3, b: 4)` |
| `rule gotDeep(?p) :- stuff(?v), deep[Int64, String](?v, ?p)` | `narrow[Pair[List[A], B]]` | `pair(a: [1, 2], b: "z")`, and not the pair with `["q"]` |
| `rule gotSame(?p) :- stuff(?v), same[Int64](?v, ?p)` | `pairOf[X, X]`, through two rules | `pair(a: 3, b: 4)` |

Each answers exactly the values of its type, out of the seven that `stuff` holds. `rule viaIS() :-
stuff(?v), pairOf[Int64, String](?v, ?p), isIS(?p)`, over `rule isIS(?p: Pair[Int64, String]) :-
true`, is true. No requirement is written anywhere in the file.

**5. What `narrow` changes in the draft.**

- The list of proofs in §3 loses one line: "a value an earlier goal binds, tested by a written
  check before the call". A written `SortDomain[T].check(?x)` stays a goal that tests. The load
  learns nothing from it.
- The only test of a value is then a typed column. `narrow` is the smallest rule that has one.
- A refusal names `narrow` to write, and not a check.
- The draft's rules become:

```anthill
rule viaSrcChecked() :- src(?l), narrow[List[Int64]](?l, ?m), isInts(?m)

rule whichC(?v, ?y: String) :- seed(?v), narrow[Int64](?v, ?n), p(?n, ?y)
rule whichC(?v, ?y: String) :- seed(?v), narrow[String](?v, ?s), p(?s, ?y)

rule intsC(?n) :- seed(?v), narrow[Int64](?v, ?n), isInt(?n)

rule withRed(?c: Colour) :- narrow[Pair](pair(a: red, b: ?c), ?p), isPair(?p)
```

What it costs: a second variable name at each use. `narrow[Int64](?v, ?n)` is about as long as
`SortDomain[Int64].check(?v)`.

**6. The sign `?:`.** One reading that fits `narrow`: `?x ?: A` is "the value of `?x`, tested as an
`A`". It is written where a value is passed, and stands for a `narrow` with a variable that has no
name:

```anthill
rule r(?x) :- p1(?x ?: Int64)             -- means: narrow[Int64](?x, ?n), p1(?n)
rule whichC(?v, ?y: String) :- seed(?v), p(?v ?: Int64, ?y)
```

`?x` keeps having no type; only `?x ?: Int64` is an `Int64`. So no variable has two types here
either. Not built: the sign is new in the grammar.

One thing to know: `?: Int64` is written today, as an anonymous variable with a type. Measured
(`twotypes/h-anon-typed.anthill`): `rule anyInt(?: Int64) :- true` loads, and `anyInt(5)` is true.
So `p(?x ?: Int64)`, one argument, and `p(?x, ?: Int64)`, two arguments, would differ by one comma.

**7. The question.** Shall narrowing be `narrow[A](?x, ?y: A)`, with the checked value in a second,
typed variable, and the draft's line "tested by a written check" be removed? Then the question of
§2.24 is answered by way A with no addition, and the sign (`?:` or another) is the next question.

**8. What the user's "yes" covers, and what it does not (2026-12-21).** The list of open questions
in the conversation had the row "`narrow[A](?x, ?y: A)` as the way to narrow, and a short sign for
it (`?:`)", and named point 7 here. The user: "2 - yes". That is decision 31: narrowing is
`narrow`, and `?:` is its short sign.

The row did not say the second half of point 7: that the draft's proof line "tested by a written
check" is removed (point 5, first line). So the answer is not taken to cover it. One thing about
that half is not in point 5 and has to be shown before it is asked: a written check IS a proof in
today's build, at a type parameter of the clause. It was built in the last step of 077 S3b
(commit be9d9d6c0), and kernel-language §5.3 says it in a sentence the user approved on
2026-12-19: "The clause proves the type itself: with a check at the parameter, or with the head's
bound." Removing the proof line takes that back. The two ways to ask: a written check stays a
proof beside `narrow`, as built; or it becomes a test that proves nothing, and `narrow` is the
only way to give an untyped value a type. Asked 2026-12-21, with its program and what today's
build answers, in §2.31. Decided: the second (decision 35).

The reading of the sign in point 6, with the one comma between `p(?x ?: Int64)` and `p(?x, ?:
Int64)`, is confirmed when its text is shown.


### 2.26 What the review of the tickets found for the draft (2026-12-21)

The user asked for a review of the open tickets of proposals 060 and 068. It is in
[`060-068-ticket-review.md`](060-068-ticket-review.md). Four things in it concern this text. Its
§5 has the programs and what each answers today.

1. **060.1 §8.21 is taken back by decision 8, and it is built.** The user, 2026-11-28: "An untyped
   column's inferred type is the rule's signature, as a written one is". Decision 8 says such a
   column has no type. Step S2 of ticket `WI-20261127-DAPCN` built §8.21, so the build of the new
   060 takes that part out again.
2. **The draft's sentence "A variable that no earlier goal binds needs no proof" is wrong for an
   operation's parameter.** Over `fact src(5)` and `fact src("junk")`, the rule `late(?x) :- ?x <=>
   Int64.add(?y, 1), src(?y)` would load by that sentence, and `Int64.add` would be passed
   `"junk"`. Today's build refuses it, and refuses the other order of the two goals too
   (`docs/measurements/060-rewrite/tickets/late.anthill`). Corrected in the draft the same day,
   with point 5.
3. **At a rule's typed column the order of two goals decides, and that is open.** With `rule
   isInt(?n: Int64) :- true`: `src(?y), isInt(?y)` is refused under the draft, and `isInt(?y),
   src(?y)` loads, and the fill of `isInt` tests the value when `src` gives it. Today both load,
   and both answer `5`. Ticket `WI-20261207-50795` calls such a difference a fault. It also bears
   on §2.25: a typed goal written before the goal that binds is a test of the value already.
   **Closed by decision 28 (point 6): both orders are refused.**
4. **Point 3a of the draft** said that a goal no clause applies to is a load error today where all
   clauses have one type. That holds for a literal only. Corrected in the draft. Two tickets that
   the user agreed to file ask for the refusal (`WI-20261207-BGPXB`, and point 3 of
   `WI-20261205-SQ17T`).

5. **Measured after the review, the same day: two goals that wait for one variable run in the
   order they are written.** Files `wake.anthill`, `wake2.anthill` and `wake3.anthill` in
   `docs/measurements/060-rewrite/tickets/`.

```anthill
rule src3(?v) :- ?v <=> [1, 2]            -- an untyped column
rule src3(?v) :- ?v <=> "junk"

operation len2(l: List[Int64]) -> Int64 = match l
  case nil -> 0
  case cons(h, t) -> 1

rule srcCheckLen(?x) :- src3(?l), SortDomain[List[Int64]].check(?l), ?x <=> len2(?l)
rule checkSrcLen(?x) :- SortDomain[List[Int64]].check(?l), src3(?l), ?x <=> len2(?l)
rule lenCheckSrc(?x) :- ?x <=> len2(?l), SortDomain[List[Int64]].check(?l), src3(?l)
```

All three load today. A call of an operation waits while its argument has no value. A check waits
too.

| query | answer today |
|---|---|
| `srcCheckLen(?x)` | `1` |
| `checkSrcLen(?x)` | `1`. The check waits. `src3` gives the value, the check runs at once, and then `len2` |
| `lenCheckSrc(?x)` | `1`, and a warning: "`m.len2` could not be evaluated by the resolver: raised match_failed(… scrutinee: "junk")". The search is marked incomplete |

In `lenCheckSrc` two goals wait for `?l`: the call of `len2`, and after it the check. When `src3`
gives `"junk"`, the call runs first. **So a check protects only the goals written after it.**

*What it means for a written check.* The draft already asks for the check "before the call". The
sentence of point 2 is corrected in the draft on these lines (§3 there), and `lenCheckSrc` is then
refused at load.

*What it means for a typed rule. This is the open question.*

```anthill
rule useLen(?l: List[Int64], ?x) :- ?x <=> len2(?l)
rule viaUseLen(?x) :- useLen(?l, ?x), src3(?l)
```

`?l` has no value when `useLen` is called. `src3` gives it one afterwards.

- **Today** the test of the column `?l` stands in front of `useLen`'s body. The test waits, and
  the call of `len2` waits after it. When `src3` gives `"junk"`, the test runs first, and fails.
  Measured: `viaUseLen(?x)` answers `1`, with no warning about `len2`. (The search then goes on to
  the limit of steps. My reading: the fill of `List[Int64]` goes on listing lists. That is another
  matter.)
- **Under the draft** (decision 7) the rule is its body, and then its fill. I wrote here first
  that `len2("junk")` would then be called, as in `lenCheckSrc`. **That was wrong.** Measured
  afterwards, with the draft's form written by hand (`wake4.anthill`: `rule useLenD(?l, ?x) :- ?x
  <=> len2(?l), SortDomain[List[Int64]].fill(?l)`): `viaD(?x)` answers `1`, with no warning, and
  the search goes on to the limit of steps, as today's does. A fill is not a check: where the
  variable has no value, the fill lists lists, and `src3` only filters them. `"junk"` is no list,
  so it never reaches `len2`.

So in both forms the program gives `1` and then never ends. The question I asked on this ("shall
the test wait in front of the body?") is withdrawn. The user's answer is point 6.

*Added later the same day.* At a type whose fill lists nothing, such as `Int64`, the question does
have a case, with a caller that the rule of point 6 does not refuse. It is §2.27.

6. **The user's answer (2026-12-21): the load refuses `viaUseLen`.** In the user's words:
   "useLen(?l, ?x) will be refised at compile time as call of typed rule with untyped variable
   without check"; "The check (untyped called typed) shoud be perform at compile time, not in
   run-time"; "during typing compiler will discover call without proof".

The whole program (`docs/measurements/060-rewrite/tickets/wake3.anthill`):

```anthill
namespace m
  import anthill.prelude.{Int64, String, List}

  rule src3(?v) :- ?v <=> [1, 2]                  -- src3's column has no written type
  rule src3(?v) :- ?v <=> "junk"

  operation len2(l: List[Int64]) -> Int64 = match l
    case nil -> 0
    case cons(h, t) -> 1

  rule useLen(?l: List[Int64], ?x) :- ?x <=> len2(?l)      -- a typed column
  rule viaUseLen(?x) :- useLen(?l, ?x), src3(?l)
end
```

Today this file loads. `viaUseLen(?x)` answers `1`, and the search then goes on to the limit of
steps.

**Why the draft does not refuse it yet.** The draft's §3 has this sentence: "A variable that no
earlier goal binds needs no proof at a typed column of a rule. The rule's fill gives it values."
At `useLen(?l, ?x)` the variable `?l` is new: no earlier goal binds it. So by the draft's words the
load finds nothing to prove there. The sentence is in the draft for a rule that lists values:

```anthill
rule hasColour() :- colour(?c)        -- ?c is new; colour's fill lists red, green and blue
```

For the load, `colour(?c)` and `useLen(?l, ?x)` are the same thing: a new variable at a typed
column. What differs is the rest of the body: in `viaUseLen` the goal `src3(?l)` has `?l` at an
untyped column.

**The rule that refuses it.** Confirmed by the user, 2026-12-21: "yes". It is decision 28.

> If a goal of the body has a variable at an untyped column, that goal may give the variable any
> value. So the variable has no proof, wherever that goal is written: before the typed goal or
> after it. Such a variable is not passed at a typed position. The program writes a check to pass
> its value on.

| body | this rule | the draft before it |
|---|---|---|
| `colour(?c)` | loads: only a typed goal has `?c` | loads |
| `useLen(?l, ?x), src3(?l)` | **refused**: `src3` has `?l` at an untyped column | loads |
| `src3(?l), useLen(?l, ?x)` | refused, for the same reason | refused |
| `src3(?v), narrow[List[Int64]](?v, ?l), useLen(?l, ?x)` | loads: `?v` has no proof, `?l` is given by `narrow`'s typed column | loads |
| `colour(?c), palette(?c)`, where `palette` is a relation of facts with no declared type | refused; written `palette(?v), narrow[Colour](?v, ?c)` | loads |

What follows from it (my reading):

- The order of two goals no longer decides whether a clause loads. That is what ticket
  `WI-20261207-50795` asks, and it closes point 3 above.
- With `narrow` (§2.25) each variable of a body is of one kind for the whole body: it has a type,
  or it has none. A check written on the same variable would change the kind in the middle of the
  body.
- A clause's own typed column follows the same rule: `rule own(?l: List[Int64]) :- isInts(?l),
  src(?l)` is refused, as `src(?l), isInts(?l)` is. `rule ownT(?l: List[Int64]) :- src(?l)` still
  loads: it passes `?l` at no typed position, and the fill of its head tests the value.

`lenCheckSrc` of point 5 is refused by it: `?l` stands at `src3`'s untyped column, and the check
is written after the call of `len2`, so it proves nothing for that call.

Still open after it: the same order of goals, where every variable stands only at typed columns.
Measured, an operation is then called with a value of another type. It is §2.27.

7. **The user (2026-12-21): "How at compile time we can know, that variable is unbound ?"** It
   cannot be known, with one exception.

   - *A variable of the rule head.* Not known. The caller may pass a value, or a variable with no
     value. The draft never assumes either (§2.15, the example `own`).
   - *A variable that is written for the first time in a goal of the body.* It is not in the rule
     head and in no earlier goal. So nothing can have given it a value when that goal starts. This
     is read from the text alone. It is the one case the draft used, in the sentence "A variable
     that no earlier goal binds needs no proof".
   - *The same variable after that goal.* Not known. `colour(?c)` gives `?c` a value. `isInt(?n)`
     gives `?n` none: the fill of `Int64` waits.

   With the rule of point 6 the load needs none of this. It reads only at which columns a variable
   stands. A variable that stands at an untyped column has no proof. A variable that stands only
   at typed columns of one type gets its value from one of them, or from a fill of that type,
   whether it has a value at a given goal or not.

Also noted there: proposal 068 uses the word "narrowing" for another thing (a call with an unbound
argument, answered by trying each case of the operation's `match`).

**The build of this text has a ticket now: `WI-20261221-KRBX3`** (filed 2026-12-21; the user:
"yes"). Its stage S0 is the approval of the text, and it lists the points that are still open:
`narrow` and its sign (§2.24, §2.25), the draft's point 3a, and points 2 and 3 above (both closed
since: point 2 in the draft, point 3 by decision 28; what is open in their place is §2.27). It waits on
the ticket of 077 (`WI-20261127-V69PS`) and on `WI-20261105-MP9C8` (a dot on a variable with no
type answers its own text today).


### 2.27 A goal that waits, and a value that is not tested yet (found 2026-12-21, after decision 28; not decided)

**What this section is for.** Decision 28 refuses a typed goal on a variable that an untyped goal
has. This section is about programs it does not refuse: every variable of the caller stands only
at typed columns. In two of them an operation is still called with a value of another type. All of
it is measured on today's build, in `docs/measurements/060-rewrite/tickets/` (`wake5-*.anthill`,
`wake6*.anthill`, `wake7*.anthill`; the answers are in `today.txt`).

**1. Two things known before.**

- A call of an operation with a variable that has no value does not run. It waits, and it runs
  when a goal gives the variable a value (`docs/terms.md`, "Wait").
- Goals that wait for one variable run in the order in which they began to wait (§2.26, point 5).

**2. Where the value comes from: a typed rule over an untyped one.**

```anthill
rule src2(?v) :- ?v <=> 5              -- an untyped column
rule src2(?v) :- ?v <=> "junk"

rule ownI(?n: Int64) :- src2(?n)
```

`ownI` loads under the decided rules. It passes `?n` at no typed position, and the fill of its
column tests the value after the body (decisions 4 and 20). It is the form of `seedInt`, and of
`narrow`. `ownI(?n)` answers `5`.

But `src2` gives `?n` the value `"junk"` first, and the test refuses it afterwards. Between the
two, the caller's variable holds `"junk"`. A goal that waits for that variable runs in between.

**3. First program: the operation is inside a typed rule** (`wake7.anthill`, `wake7-d.anthill`).

```anthill
namespace m
  import anthill.prelude.{Int64, String, List}
  import anthill.reflect.{SortDomain}

  rule src2(?v) :- ?v <=> 5
  rule src2(?v) :- ?v <=> "junk"

  operation inc5(n: Int64) -> Int64 = match n      -- it raises on any value but 5,
    case 5 -> 6                                    -- so a call with "junk" is seen

  rule ownI(?n: Int64) :- src2(?n)
  rule useInt(?n: Int64, ?x) :- ?x <=> inc5(?n)
  rule viaUseInt(?x) :- useInt(?k, ?x), ownI(?k)
end
```

In `viaUseInt`, `?k` stands at two typed columns of type `Int64`, and at no untyped column. So
decision 28 does not refuse it.

| the form of `useInt` | `viaUseInt(?x)` answers |
|---|---|
| today: `rule useInt(?n: Int64, ?x) :- ?x <=> inc5(?n)`. The test of `?n` stands in front of the body | `6`, no warning |
| the draft's form, written by hand: `rule useIntD(?n, ?x) :- ?x <=> inc5(?n), SortDomain[Int64].fill(?n)` | `6`, and a warning: "`m.inc5` could not be evaluated by the resolver: raised match_failed(occurrence: var_ref(name: n), scrutinee: "junk")". The search is marked incomplete |

*The misunderstanding, in the user's words* (2026-12-21): "or you think, that when we do lowering
tyoped rules to untyped, we can put received untyped rule in tyoed context again. But not, the
goal of type analysis is prevent leakage." That is what my hand-typed files do, and it is a wrong
way to show a program. What is right:

- The type analysis is done on the typed program, `wake8.anthill` below. It passes, and it should.
- The lowered rules are what runs. Nobody writes them, and they are not analysed again.
- The hand-typed files are for one thing: to run a lowering that today's build cannot produce.
  What they show is about the lowering, and not about the analysis. After the lowering of the
  draft ("the body, then the fill") a value of another type reaches `inc5`. After today's
  lowering ("the test, the body, then the fill") it does not. So the analysis proves that `inc5`
  gets an `Int64`, and the draft's lowering does not keep that.
- Measured with every typed rule lowered by hand, so that no typed rule is left in the file
  (`wake8-l.anthill`, the draft's lowering: `6`, and the warning that `inc5` was called with
  `"junk"`; `wake8-l-n.anthill`, with the check in front: `6`, no warning).

*`useIntD` is not a program one writes.* The user, 2026-12-21, on the second line of the table: "I
can't understand -- ?n is untyped". That is so: in `useIntD` the rule head writes no type for
`?n`. Under the new rules a person who wrote it would be refused at load: an untyped column
passed to an operation (the draft's §2). There is one program, the one above, and in it `?n` is
typed: `rule useInt(?n: Int64, ?x) :- ?x <=> inc5(?n)`. The two lines of the table are two
meanings of that one rule, when the program runs:

- *Today (built):* the test of `?n`, then the body, then the fill.
- *The draft's §1 (not built):* "`rule p(?x: T) :- body` means `rule p(?x) :- body,
  SortDomain[T].fill(?x)`". For `useInt` that is `rule useInt(?n, ?x) :- ?x <=> inc5(?n),
  SortDomain[Int64].fill(?n)`. The type has moved from the rule head to the last goal.

The draft's form is not built. So its right-hand side is typed in by hand, as an ordinary rule,
and that is `useIntD`. It loads today because today's build still finds a type for a column with
no written type (060.1 §8.21; decision 8 takes that back).

*One name for one variable.* The user, 2026-12-21: "We have no ?k in useIntD at all." That is
so. `?k` is the caller's name for the variable, and inside `useInt` the same variable is called
`?n`. I used both names for one variable. `wake8.anthill` is the program above with one name,
`?n`, in every rule, and with nothing else in the file:

```anthill
namespace m
  import anthill.prelude.{Int64, String}

  rule src2(?n) :- ?n <=> 5
  rule src2(?n) :- ?n <=> "junk"

  -- an operation that says so when it is given a value that is not 5
  operation inc5(n: Int64) -> Int64 = match n
    case 5 -> 6

  rule ownI(?n: Int64) :- src2(?n)
  rule useInt(?n: Int64, ?x) :- ?x <=> inc5(?n)
  rule viaUseInt(?x) :- useInt(?n, ?x), ownI(?n)
end
```

| file | the order in which `useInt` runs | `viaUseInt(?x)` answers |
|---|---|---|
| `wake8.anthill`, the program | today's: the test of `?n`, the body, the fill | `6`, no warning |
| `wake8-d.anthill`, typed in by hand | the draft's line: the body, the fill | `6`, and the warning: `inc5` is called with `"junk"` |
| `wake8-n.anthill`, typed in by hand | point 6a: the check, the body, the fill | `6`, no warning |

*Each rule is typed alone.* The user, 2026-12-21: "so inc5(?n) is a load error"; "Why you don't see
it -- because you assume some other form ? Or you does not define typed/untyped?"; "Are typing for
many rules are bounded ?" My reading of the last question: is the typing of one rule tied to the
typing of other rules. The answers:

- `inc5(?n)` in `useIntD` is a load error under the new rules. Typed and untyped are defined by
  what the rule head writes, and `useIntD`'s head writes no type for `?n`.
- I did assume another form: `useIntD` is an order of running, typed in by hand, and I showed it
  as a program.
- The typing of one rule is tied to other rules only through their rule heads. A goal is checked
  against the head of the rule it calls, and never against that rule's body (decision 8). So `?n`
  in a rule gets no type from a variable of its caller.
- At load the program above has no fault. `ownI`: its head types `?n`, and its body passes `?n`
  to the untyped `src2`, where nothing is to prove. `useInt`: its head types `?n`, so `inc5(?n)`
  gets a proven value. `viaUseInt`: `?n` stands at the `Int64` column of `useInt` and at the
  `Int64` column of `ownI`, and at no untyped column.
- So what goes wrong is no matter of typing. It is the moment at which the test of a typed
  column runs, when the program runs.

*How a body variable gets its type.* The user, 2026-12-21: "I see, that you can think, that we
receive type from inference for ?k, but how?"

- In the program (`wake8.anthill`; the caller's variable is `?n` there, `?k` in `wake7.anthill`):
  from the rule heads that its two goals call. `useInt`'s head writes `?n: Int64`, and `ownI`'s
  head writes `?n: Int64`. The load reads these two heads and nothing else. It is the rule of
  decision 28's table: a variable that only typed goals have.
- In the hand-typed `useIntD`: in no way. Its head writes no type. So under the new rules the
  caller's variable has no type there either, and the caller is refused too (decision 28: the
  variable stands at an untyped column of `useIntD`, and is passed to `ownI`'s typed column).
  Today's build loads the file because today it still finds `Int64` for `useIntD`'s column from
  `inc5`'s parameter in the body (060.1 §8.21, built; decision 8 takes it back). That is one more
  reason why `useIntD` is no program.

What happens, step by step (read from the two results and from point 1; not traced). Here `?k` is
the caller's name of `?n`, as in `wake7.anthill`:

- *Today.* `useInt` is entered with `?k`, which has no value. The test of its column begins to
  wait. Then the call of `inc5` begins to wait. `ownI`'s body gives `?k` the value `"junk"`. The
  test runs first, and fails. `inc5` is not called with `"junk"`.
- *The draft's form.* The call of `inc5` begins to wait. Then the fill of `Int64` runs. It lists
  nothing, and begins to wait too (the draft's §1). `ownI`'s body gives `"junk"`. The call of
  `inc5` runs first.

At a type whose fill lists values, the draft's form does not show this. The fill gives the
variable a list before the second goal runs (`wake6-d-list.anthill`: `1`, no warning, and then the
search goes on to the limit of steps). That is why the program of §2.26, point 5, did not show it.

**4. Second program: the operation is written in the caller, in front of the typed goal**
(`wake7.anthill`; at a list, `wake5-own.anthill`). The file is the one of point 3, with these two
rules:

```anthill
  rule opThenOwnI(?x) :- ?x <=> inc5(?k), ownI(?k)
  rule ownIThenOp(?x) :- ownI(?k), ?x <=> inc5(?k)
```

| query | answers today |
|---|---|
| `opThenOwnI(?x)` | `6`, and the same warning: `inc5` is called with `"junk"`. The search is marked incomplete |
| `ownIThenOp(?x)` | `6`, no warning |

Here the call of `inc5` begins to wait before `ownI` is entered. So it is ahead of `ownI`'s test,
today too. The same at a list: `rule opThenOwnT(?x) :- ?x <=> len2(?m), ownT(?m)` gives the
warning, and `rule ownTThenOp(?x) :- ownT(?m), ?x <=> len2(?m)` does not.

**5. The same with `narrow`** (`wake5-narrow.anthill`, `wake5-narrow-d.anthill`). In §2.25,
point 4, I wrote that with `narrow` no order of goals can make a clause unsound. That was
reasoned. Measured, it is wrong for one order. The source is `src3`, which gives `[1, 2]` and
`"junk"`; `len2` is the operation of §2.26, point 5.

| the body | today's form: `rule narrowT(?x, ?y: List[Int64]) :- ?y <=> ?x` | the draft's form by hand: `rule narrowD(?x, ?y) :- ?y <=> ?x, SortDomain[List[Int64]].fill(?y)` |
|---|---|---|
| `src3(?v), narrow(?v, ?m), ?x <=> len2(?m)` | `1` | `1` |
| `?x <=> len2(?m), narrow(?v, ?m), src3(?v)` | `1`, then the limit of steps | `1`, then the limit of steps |
| `narrow(?v, ?m), ?x <=> len2(?m), src3(?v)` | `1`, then the limit of steps | not run |
| `?x <=> len2(?m), src3(?v), narrow(?v, ?m)` | `1` | `1`, and the warning: `len2` is called with `"junk"` |

In the last line the call of `len2` waits for `?m`. `narrow`'s body gives `?m` the value `"junk"`,
and its test comes after. Today's form gives no warning there. My reading, not traced: today the
load finds a type for `narrow`'s first column too, from `?y <=> ?x`, and tests `"junk"` when
`narrow` is entered. Decision 8 takes that away.

**6. Ways.**

- *Way 1: the test of a typed column begins to wait in front of the body, as it does today.* It
  runs at the moment the variable gets a value. Where nothing gave a value by the end of the body,
  the fill lists, as in the draft. It stands where the draft's fill stands: at a call that passes
  a variable nothing has proven. A program writes nothing new. It closes the first program. It
  does not close the second: there the operation waits before the typed rule is entered.
- *Way 2: the draft as it is: the body, and then the fill.* The first program then calls `inc5`
  with `"junk"`. The load cannot refuse it well. It knows that `?k` is new at `useInt` (§2.26,
  point 7). It does not know that `ownI` takes its value from an untyped column: that is in
  `ownI`'s body, and at a goal the load reads only the head (decision 8). So it could only refuse
  every two typed goals that share a new variable, and that refuses `colour(?c), paint(?c)` too.
- *Way 3: the value reaches the caller's variable only after the test.* A clause whose typed
  column a body goal has at an untyped column runs its body on a variable of its own, tests the
  value, and then gives it to the caller's variable. It closes both programs, with nothing in
  front of a body. Its cost: where the caller passes a value, the body no longer starts from it.
  `seedInt(5)` would go over every fact of `seed` and compare afterwards, unless the value is
  walked first to see that no variable is in it. Reasoned, not measured.

For the second program, after way 1, there are two ways. Way 3 needs neither.

- *At load:* a call of an operation with a new variable is refused. A new variable is one that is
  not in the rule head and in no earlier goal (§2.26, point 7). Nothing can have given it a
  value, so the call can only wait. `?x <=> inc5(?k), ownI(?k)` is refused, and the program writes
  the call after `ownI(?k)`.
- *When the program runs:* among the goals that wait for a variable, a test of its type runs
  first.

**6a. Way 1 as a change of the draft's text.** Two passages of the draft's §1 and one of its
opening rule. **Applied 2026-12-21: the user, "yes" (decision 29).** The table of §1 and the
sentences of §3, §5, §8 and of the 077 changes 3 and 4 that named "the fill after the body" are
reworded with it.

- *Draft now* (§1): "A typed column means the body, then the fill of the type." and the line
  "`rule p(?x: T) :- body` means `rule p(?x) :- body, SortDomain[T].fill(?x)`" and "The fill
  stands after the body. In front of the body it would list a recursive type without end, before
  the body could refuse anything."
- *New* (§1): "A typed column `?x: T` does two things when a goal of the rule runs. It tests: a
  value that `?x` gets is tested with the check of `T` at the moment `?x` gets it. It lists: if
  `?x` has no value when the body ends, the fill of `T` gives it each value of `T`." and "The
  fill stands after the body. In front of the body it would list a recursive type without end,
  before the body could refuse anything."
- *Removed:* the line with a rule on its right-hand side. Read as a program, that right-hand side
  has an untyped column, and a body that passes it at a typed position is a load error (the user:
  "so inc5(?n) is a load error"). The draft says in words what runs, and writes no second rule.
- *Draft now* (the rule, item 1): "After the body, the column's fill runs. If the body left `?x`
  unbound, the fill gives it each value of `T`, one answer per value. If the body bound `?x`, the
  fill tests the value."
- *New:* "A value that `?x` gets is tested at the moment it gets it. If `?x` has no value when
  the body ends, the column's fill gives it each value of `T`, one answer per value."
- *Unchanged:* a call that passes a proven value runs no test (§3). A value that nothing proves is
  refused at load. So the test is never run on a value at the call. It waits for a variable that
  has no value.
- *Why:* point 3. `?n` has no value when `useInt` takes it. `ownI` gives it `"junk"` for a moment.
  The test must be waiting already then.
- *Measured* (`wake8-n.anthill`, the order "the check, the body, the fill", typed in by hand):
  `viaUseInt(?x)` answers `6`, no warning.

**7. Recommended.** Way 1, and for the second program the refusal at load. Way 1 is what is built,
and it is measured. The refusal is one rule that the load decides from the text.

Why the two are enough (reasoned, not measured): a variable is new at exactly one goal. If that
goal is a typed goal of a rule, the test begins to wait there, ahead of every later goal. If it is
an untyped goal, decision 28 holds the variable back. If it is a call of an operation, the call is
refused. So no operation waits for a variable ahead of the variable's test.

**8. The questions, one at a time.** First: way 1, for the first program. Decided 2026-12-21:
"yes" (decision 29). Then what decision 29 does to decision 20 (§2.28): decided, decision 30.
Then the second program (point 4): decided, decision 33 (§2.29). Then `narrow` (§2.25, point 7).


### 2.28 After decision 29: is a typed column of the clause still refused after an untyped goal? (asked 2026-12-21; decided the same day: no, decision 30)

**What this section is for.** Decision 20 refuses a clause that has one of its own typed columns
at an untyped column of a body goal, and then passes it at a typed position. Its reason was a
fault of the lowering the draft had then. Decision 29 has corrected that lowering. This section
asks whether the refusal stays.

**1. The program** (`docs/measurements/060-rewrite/tickets/own-after29.anthill`; the whole file,
without its comment lines at the top):

```anthill
namespace m
  import anthill.prelude.{Int64, String}

  rule src2(?n) :- ?n <=> 5
  rule src2(?n) :- ?n <=> "junk"

  -- an operation that says so when it is given a value that is not 5
  operation inc5(n: Int64) -> Int64 = match n
    case 5 -> 6

  rule isInt(?n: Int64) :- true

  rule own(?n: Int64, ?x) :- src2(?n), ?x <=> inc5(?n)
  rule ownLate(?n: Int64, ?x) :- ?x <=> inc5(?n), src2(?n)
  rule viaOwn(?x) :- isInt(?n), own(?n, ?x)
end
```

Every rule is written as a person writes it. Nothing is lowered by hand.

In `own`, the rule head writes `?n: Int64`. The body passes `?n` to `src2`, whose column has no
type, and then to `inc5`, whose parameter is an `Int64`.

**2. What the decided rules say.** `own` is refused at load by decision 20: `src2` has `?n` at an
untyped column, so `?n` has no proof at `inc5(?n)`. `ownLate` is refused by decision 28, as I read
it for a column of the clause (§2.26, point 6). The program writes a check:

```anthill
rule ownC(?n: Int64, ?x) :- src2(?n), SortDomain[Int64].check(?n), ?x <=> inc5(?n)
```

**3. Why decision 20 refused it** (§2.15, point 3). In the lowering of that day the test of `?n`
ran after the body. So `src2` gave `"junk"`, and the operation ran with it before the test.
Measured then with the lowered rule typed in by hand (`ownBig3`: a warning, and a search marked
incomplete).

**4. What happens with the corrected lowering.** Decision 29: a value that a typed column gets is
tested at the moment it gets it. Today's build runs in that order. Measured today, on the file of
point 1:

| query | answers | is `inc5` called with `"junk"`? |
|---|---|---|
| `own(?n, ?x)` | `?n = 5, ?x = 6` | no |
| `ownLate(?n, ?x)`: the call of `inc5` is written first | `?n = 5, ?x = 6` | no |
| `viaOwn(?x)`: the caller has `?n` at `isInt`'s typed column first | `?x = 6` | no |
| `own(5, ?x)` | `?x = 6` | no |

So the reason of point 3 is gone. `inc5` is never given `"junk"`.

**5. Two ways.**

- *Way 1: `own` loads.* A typed column of the clause is proven in the whole body. Its type is
  written in the rule head, and every value it gets is tested at the moment it gets it.
  Decision 20 is taken back. Decision 28 stays for a variable that the rule head does not type:
  `rule viaSrc() :- src(?l), isInts(?l)` is refused, in either order of its goals.
  - "Typed by the rule head" then means typed in the whole clause. That is one rule.
  - `rule seedInt(?v: Int64) :- seed(?v)` and `rule ownBig(?v: Int64) :- seed(?v), gt(?v, 3)` are
    then treated alike. Under decision 20 the first loads and the second is refused, though the
    value is tested in the same way in both.
  - The sentence of kernel-language §5.3 that the user approved on 2026-12-19 stays as it is: "The
    clause proves the type itself: with a check at the parameter, or with the head's bound."
    Decision 20 would have changed it (§2.15, point 6).
- *Way 2: `own` stays refused.* The program writes the check, or takes the value through a typed
  rule. Nothing changes in the draft's §3. The refusal then protects nothing when the program
  runs. What it gives: a reader sees a written check at each place where a value from an untyped
  column enters a typed variable.

**6. Recommended: way 1.** The refusal was made for a fault that is corrected, and way 1 is the
simpler rule.

**7. The question.** Shall `own` load (way 1)?

**Decided 2026-12-21: way 1** (decision 30). The user: "ok, now can commit and push,", and then
"Are exists other open questions?".


### 2.29 An operation called with a new variable (asked 2026-12-21; decided the same day: way 1, decision 33)

**What this section is for.** A typed rule tests a value at the moment its variable gets it
(decision 29). An operation has no such test. This section asks what the load does with a call of
an operation whose argument is a *new variable* ([terms](../terms.md)): a variable that is not in
the rule head and in no earlier goal of the body. It is the question of §2.27, point 4, with one
program and one name for each variable.

**1. The program** (`docs/measurements/060-rewrite/tickets/op-first.anthill`; the whole file,
without its comment lines at the top):

```anthill
namespace m
  import anthill.prelude.{Int64, String}

  rule src2(?n) :- ?n <=> 5
  rule src2(?n) :- ?n <=> "junk"

  -- an operation that says so when it is given a value that is not 5
  operation inc5(n: Int64) -> Int64 = match n
    case 5 -> 6

  rule ownI(?n: Int64) :- src2(?n)
  rule useInt(?n: Int64, ?x) :- ?x <=> inc5(?n)

  rule opFirst(?x) :- ?x <=> inc5(?n), ownI(?n)
  rule opLast(?x) :- ownI(?n), ?x <=> inc5(?n)
  rule opInRule(?x) :- useInt(?n, ?x), ownI(?n)
end
```

Every rule is written as a person writes it. Nothing is lowered by hand. `src2` gives the number
5 and the string `"junk"`. `inc5` reports it when it is called with a value that is not 5.

**2. What the decided rules say of each rule.**

| rule | under the decided rules | why |
|---|---|---|
| `ownI` | loads | the rule head types `?n` (decision 30) |
| `useInt` | loads | the rule head types `?n`, so `?n` is proven at `inc5(?n)` |
| `opLast` | loads | `?n` is new at `ownI`'s typed column; after that goal it is proven at `Int64` |
| `opInRule` | loads | `?n` is new at `useInt`'s typed column; after that goal it is proven at `Int64` |
| `opFirst` | not decided | `?n` is new at `inc5`'s parameter. The draft's §3: "What the load asks of such a call is not decided" |

**3. Measured today** (the CLI built 2026-12-21 on the merged tree; from the file's directory,
`anthill query --max-steps 20000 -p op-first.anthill -i "m.*" -i "anthill.prelude.*" '<goal>'`;
the raw lines are in `tickets/today.txt`):

| query | answers | is `inc5` called with `"junk"`? |
|---|---|---|
| `opFirst(?x)` | `?x = 6`, and the search is marked incomplete | **yes**: "`m.inc5` could not be evaluated by the resolver: raised match_failed(occurrence: var_ref(name: n), scrutinee: "junk")" |
| `opLast(?x)` | `?x = 6` | no |
| `opInRule(?x)` | `?x = 6` | no |

**4. Why `opFirst` calls `inc5` with `"junk"`.** In steps:

1. `?x <=> inc5(?n)`. `?n` has no value. The call waits for `?n`.
2. `ownI(?n)` is entered. Its column is typed and `?n` has no value, so its test of `?n` waits for
   `?n` too. It began to wait after the call did.
3. `ownI`'s body runs. `src2(?n)` gives `?n` the value 5, and in its second clause `"junk"`.
4. The goals that wait for `?n` run in the order in which they began to wait. So `inc5` is called
   first, and `ownI`'s test runs second. With `"junk"`, `inc5("junk")` is called, and then the
   test fails.

In `opLast`, `ownI` has given and tested the value before the call is reached. In `opInRule`, the
call is inside `useInt`, and `useInt`'s test of `?n` began to wait before the call did.

**4a. Is this the question that decision 29 answered?** The user, 2026-12-21: "1 - it is not the
same question as before?   Show me a full program". Nearly, and the program of point 1 holds
both.

| | the question before | this question |
|---|---|---|
| the clause | `rule opInRule(?x) :- useInt(?n, ?x), ownI(?n)` | `rule opFirst(?x) :- ?x <=> inc5(?n), ownI(?n)` |
| where the call `inc5(?n)` is written | inside the typed rule `useInt` | in the clause itself, in front of `ownI` |
| what tests `?n` before the call | `useInt`'s typed column | nothing |
| what was asked | where the test of a typed column waits | what the load does with the call |
| the answer | decision 29: at the moment the variable gets a value; built so | not decided |
| measured today | `?x = 6`, no warning | `?x = 6`, and `inc5` is called with `"junk"` |

The same in both: `src2`, `ownI`, `inc5`, and the one wrong value, `"junk"`. Decision 29 does not
reach `opFirst`, because no typed column stands between `?n` and the call there.

What does reach it is the rule the user gave for decision 28: "during typing compiler will
discover call without proof". At `inc5(?n)` nothing has proven `?n`. Way 1 below is that rule,
with no exception for an operation. The difference from decision 28's program: there the variable
got its value from an untyped rule; here it gets it from a typed rule, written after the call. So
every value in `opFirst` has its type. Only the order is wrong.

**5. Two ways.**

- *Way 1: the load refuses `opFirst`.* A new variable is not passed to an operation.
  - What changes in the draft, §3.
    - *Draft now:* "An operation has no fill. A call of an operation with a variable that has no
      value waits until a goal gives the value. What the load asks of such a call is not decided
      (§10, point 6)."
    - *New:* "An operation has no fill, and no test in front of its body. So a new variable is
      not passed to an operation. The load refuses the call, and says to write first the goal
      that gives the value."
    - *Why:* §3's general rule already refuses a value with no proof. Its one exception is a new
      variable at a typed column of a rule, where the rule's fill gives the values and its test
      waits in front of the body. An operation has neither, so the exception does not hold
      there. No new mechanism is added.
  - What the program writes instead: `opLast` (the goal that gives the value comes first), or
    `opInRule` (the call is inside a typed rule). Both are measured in point 3.
  - What stays possible: to call an operation before its argument has a value, through a typed
    rule. A test written in front of the goals that give its arguments, so that a branch stops
    early, is written so: `rule ltT(?a: Int64, ?b: Int64) :- lt(?a, ?b)`, then `ltT(?x, ?y),
    dom(?x), dom(?y)` (reasoned, not run).
  - What the load could say: "`?n` has no value at `inc5(?n)`, and no earlier goal of `opFirst`
    gives it one: write the goal that gives it before the call".
  - Cost: a clause that calls an operation before the goal that gives its argument is reordered
    or wrapped. How many clauses of the standard library, the examples and the tests this
    refuses is not counted (the draft's §10, point 3).
- *Way 2: `opFirst` loads, and the order of step 4 changes.* When a variable gets a value, the
  tests of typed columns that wait for it run before any other goal that waits for it. With
  `"junk"`, `ownI`'s test fails first, and `inc5` is not called. `opFirst(?x)` would answer `?x =
  6` with no warning. Not measured: it is not built.
  - What changes in the draft: two additions.
    - §1, *New:* "When a variable gets a value, the tests of typed columns that wait for the
      variable run before any other goal that waits for it."
    - §3, a new line in the list of proofs: "a new variable at an operation's parameter, if a
      later goal of the body has it at a typed column of the same type". Without that line
      `rule opOnly(?x) :- ?x <=> inc5(?n)` would load, and wait without end.
  - Cost: whether a clause is sound then depends on the order in which waiting goals run. That is
    a property of the run, not of the load. The search has to be changed to keep that order
    (today: the order in which the goals began to wait), and every later change of the search
    has to keep it too.

Not offered: a test that the call of the operation runs itself on its argument. Decisions 1 and 7
exclude it: a walk of a value is written in the program, and the caller proves what it passes.

**6. Recommended: way 1.** It adds no rule: it is §3's general rule, with no exception at an
operation. Everything is decided at load (item 6 of the draft's opening rule, "Types are decided
at load"). And nothing is lost: `opInRule` does what `opFirst` wanted.

Both ways also settle the one order of `narrow` that §2.27, point 5 measured wrong, `?x <=>
len2(?m), src3(?v), narrow(?v, ?m)`. Under way 1 it is refused at load, since `?m` is new at
`len2(?m)`. Under way 2 `narrow`'s test runs before the call (reasoned, not run).

**7. The question.** Shall the load refuse `opFirst`, because `?n` is a new variable at the call
`inc5(?n)` (way 1)?

**Decided 2026-12-21: way 1** (decision 33). The user: "1 - way1". The draft's §3 has the *New*
text of point 5, with the three clauses of point 1 as its example.


### 2.30 Two sentences of the draft's §3 that I called my reading (shown 2026-12-21; the first is decision 6; the second is confirmed, decision 34)

**What this section is for.** When decision 28 was written into the draft's §3, two sentences
were added beside it, and I told the user that they were my reading and not the user's words. The
user, 2026-12-21: "5 - show mw those sentences with context". This section shows both. The first
turns out to be decision 6, which the user made and the draft's §2 already says. Only the second
is new.

**1. Where they stand.** The draft's §3, word for word. The two sentences are marked [1] and [2]:

> **A variable at an untyped column has no proof.** If a goal of the body has a variable at an
> untyped column, that goal may give the variable any value. So the variable has no proof,
> wherever that goal is written: before the typed position or after it. The second line above
> does not hold for it. It is passed at a typed position only after a written check.
>
> [1] The same holds for a column of the clause's own head with no type (§2): the caller may pass
> any value there. [2] It holds too for what `<=>` joins with such a variable: another variable, a
> part of it, or a value built of it.
>
> **A variable that the rule head types is proven in the whole body.** …

The first paragraph is decision 28. The last is decision 30.

**2. The program** (`docs/measurements/060-rewrite/tickets/own-column.anthill`; the whole file,
without its comment lines at the top):

```anthill
namespace m
  import anthill.prelude.{List, Int64, String}

  rule isInts(?l: List[Int64]) :- true
  rule isInt(?n: Int64) :- true

  rule src(?l) :- ?l <=> [1, 2]
  rule src(?l) :- ?l <=> "junk"

  -- sentence 1: a column of the clause's own head with no type
  rule r(?l) :- isInts(?l)
  rule rT(?l: List[Int64]) :- isInts(?l)
  rule callR() :- src(?v), r(?v)

  -- sentence 2: what `<=>` joins with a variable that has no proof
  rule viaAlias() :- src(?l), ?m <=> ?l, isInts(?m)
  rule viaAliasLate() :- isInts(?m), ?m <=> ?l, src(?l)
  rule viaPart() :- src(?l), ?l <=> [?h, ?k], isInt(?h)
end
```

The draft's rules are not built. "Today" below is today's build, which still reads the type of an
untyped column off the rule's body (060.1 §8.21). Decision 8 takes that back.

**3. Sentence [1] is decision 6.** `rule r(?l) :- isInts(?l)`: the rule head writes no type for
`?l`, and the body passes `?l` to `isInts`, whose column is `List[Int64]`.

| | `rule r(?l) :- isInts(?l)` | `rule rT(?l: List[Int64]) :- isInts(?l)` |
|---|---|---|
| under the draft | refused at load: nothing proves `?l` | loads |
| today (measured) | loads; `r([1, 2])` is true; the query `r("junk")` is refused where it is loaded, "type mismatch in r._1 (rule-column): expected List[T = Int64], got String" | loads; `rT([1, 2])` is true |

This is not a new reading. It is decision 6, in the user's words: "untyped column with no written
check -- should be refused at load". The draft's §2 says it with two examples that the user has
read: `rule viaColour(?x) :- colour(?x)` is refused and `rule viaColourT(?x: Colour) :-
colour(?x)` loads; `rule len(?l, ?n) :- List.length(?l, ?n)` is refused and `rule lenT(l: List, n:
Int64) :- List.length(l, n)` loads. Sentence [1] only says in §3 what §2 says. I was wrong to list
it as unconfirmed.

Why it must be so: under decision 8 the head of `r` says nothing of its column. If `r` loaded,
`callR` could pass it the value that `src` gave, `"junk"` too. Under decision 7 nothing would test
that value before `isInts` gets it.

**4. Sentence [2]: `<=>` makes two names one value.**

| clause | under the draft | today (measured) |
|---|---|---|
| `rule viaAlias() :- src(?l), ?m <=> ?l, isInts(?m)` | refused: `?m` is the value of `?l`, which `src` gave at an untyped column | loads; true |
| `rule viaAliasLate() :- isInts(?m), ?m <=> ?l, src(?l)` | refused, for the same reason | loads; true, and then the search stops at its step limit |
| `rule viaPart() :- src(?l), ?l <=> [?h, ?k], isInt(?h)` | refused: `?h` is a part of `?l` | loads; true |

What the sentence changes:

- For `viaAlias` and `viaPart`, nothing. `?m` and `?h` have none of the five proofs of §3, so the
  clauses are refused without it.
- For `viaAliasLate`, the verdict. Without the sentence, `?m` is a new variable at `isInts`'s
  typed column, and `?m` itself stands at no untyped column, so the clause would load. With `?l`
  written in place of `?m` it is `rule viaSrcLate() :- isInts(?l), src(?l)`, which decision 28
  refuses. The sentence makes the two alike: a second name given with `<=>` does not change
  whether a clause loads.

Today's build reads `<=>` in the same way where it proves: at a type parameter of the clause, a
check of `?x` proves `?y` if the clause has `?y <=> ?x` (077 S3b, commit be9d9d6c0).

**5. The question.** Is sentence [2] what you mean: `viaAliasLate` is refused at load, as
`viaSrcLate` is?

**Decided 2026-12-21: yes** (decision 34). The user: "yes", and then "(its about 5)". One thing
is said beside it in the draft, so that the two paragraphs do not read against each other: a
variable that the rule head types is proven in the whole body also where `<=>` joins it with a
variable that has no proof (decision 30). `narrow`'s own body is that case.


### 2.31 A written check beside `narrow`: does it still prove a value? (asked 2026-12-21; decided the same day: way 2, decision 35)

**What this section is for.** Decision 31 makes `narrow` the way to give a value with no type a
type. The draft's §3 still lists a second way: "a value tested by a written check before the
call: `SortDomain[X].check(?x)`". The user's "2 - yes" did not cover whether that line stays
(§2.25, point 8). This section asks it.

**1. The program** (`docs/measurements/060-rewrite/tickets/check-or-narrow.anthill`; the whole
file, without its comment lines at the top):

```anthill
namespace m
  import anthill.prelude.{Int64, String}
  import anthill.reflect.{SortDomain}

  rule src2(?x) :- ?x <=> 5
  rule src2(?x) :- ?x <=> "junk"

  -- an operation that says so when it is given a value that is not 5
  operation inc5(y: Int64) -> Int64 = match y
    case 5 -> 6

  rule narrow[A](?x, ?y: A) :- ?y <=> ?x

  rule viaCheck(?r) :- src2(?x), SortDomain[Int64].check(?x), ?r <=> inc5(?x)
  rule viaNarrow(?r) :- src2(?x), narrow[Int64](?x, ?y), ?r <=> inc5(?y)

  -- the check, and `narrow`, written after the call
  rule viaCheckLate(?r) :- src2(?x), ?r <=> inc5(?x), SortDomain[Int64].check(?x)
  rule viaNarrowLate(?r) :- src2(?x), ?r <=> inc5(?y), narrow[Int64](?x, ?y)
end
```

The names mean the same in every rule. `?x` is the value that `src2` gives: `5` or `"junk"`. It
has no type. `?y` is the value after `narrow`: an `Int64`. `?r` is the result.

- `viaCheck` has ONE variable for the value. Before the check, `?x` has no proof. After the check,
  the same `?x` is passed to `inc5`.
- `viaNarrow` has TWO. `?x` is never passed at a typed position. `narrow` gives the tested value
  to `?y`, at its typed column, and `?y` is passed to `inc5`.

**2. Measured today** (the build of 2026-12-21; `tickets/today.txt`).

| clause | today |
|---|---|
| `rule viaNothing(?r) :- src2(?x), ?r <=> inc5(?x)` (in `check-or-narrow-none.anthill`) | refused at load: "expected Int64, got a value of some type … a test narrows `x` first" |
| `viaCheck` | loads; `?r = 6` |
| `viaNarrow` | loads; `?r = 6` |
| `viaCheckLate` | loads; `?r = 6`, and `inc5` is called with `"junk"` |
| `viaNarrowLate` | loads; `?r = 6`, and `inc5` is called with `"junk"` |

What the table shows of the written check: today's build takes it as a proof wherever it is
written in the clause. `viaCheckLate` writes it after the call. It loads, and the operation is
called with `"junk"`. The draft's line says "before the call". That word is not built.

**3. The same at a type parameter of the clause.** This is the one place where today's build asks
a clause for a proof. Kernel-language §5.3: "The clause proves the type itself: with a check at
the parameter, or with the head's bound." It was built in 077 S3b. The whole file
(`tickets/check-or-narrow-param.anthill`; `goNarrow` is in `check-or-narrow-param-narrow.anthill`,
so that the first file loads):

```anthill
namespace m
  import anthill.prelude.{Int64, String}
  import anthill.reflect.{SortDomain}

  fact vals("i", 1)
  fact vals("s", "a")

  sort Wrap[T]
    rule el(?x: T) :- true
  end

  rule narrow[A](?x, ?y: A) :- ?y <=> ?x

  sort Fwd[E]
    rule goCheck(?t) :- vals(?t, ?x), SortDomain[E].check(?x), Wrap[E].el(?x)
    rule goNarrow(?t) :- vals(?t, ?x), narrow[E](?x, ?y), Wrap[E].el(?y)
  end
end
```

| clause | today |
|---|---|
| `goCheck` | loads; `Fwd[Int64].goCheck(?t)` answers `"i"`, and `Fwd[String].goCheck(?t)` answers `"s"` |
| `goNarrow` | refused at load: "type mismatch in narrow._1 (rule-column): expected E, got a value of some type" |

Why `goNarrow` is refused today: the build reads a type for `narrow`'s first column off its body,
`?y <=> ?x`. So that column is an `A` today, though the rule head writes no type there. Decision 8
takes that reading away: an untyped column has no type. Then `goNarrow` loads. That is reasoned.
It is not built.

**4. The ways.**

*As built: a check proves its variable in the whole clause, wherever the check is written.* The
table of point 2 shows what is wrong with it: `viaCheckLate`. Not offered.

*Way 1: a check proves its variable in the goals written after it.* This is the draft's §3 as it
stands. The load reads a body in order. Before the check, `?x` has no proof. After it, `?x` is an
`Int64`. So one variable has two states in one body. That is what the user asked about in §2.25:
"it is unclear how it have two types". Two more things follow:

- The load must know one name, `SortDomain[…].check`, as the goal that proves. A check that a
  program puts inside a rule of its own, `rule isInt(?x) :- SortDomain[Int64].check(?x)`, proves
  nothing to a caller of `isInt`. The load reads only the head of a called rule (decision 8).
- "Written after it" has to be said for each form of a body: a check inside one side of an `or`,
  and a check inside `not`.

*Way 2: only a typed column proves.* The draft's §3 loses its third line. A written check stays a
goal that tests a value. The load learns nothing from it. Every variable has one state in the
whole clause: proven, or not. A value with no type gets one by passing through a rule that has an
untyped column and a typed column. `narrow` is the smallest such rule. It is an ordinary rule: the
load knows no name.

| clause | today (measured) | way 1 | way 2 |
|---|---|---|---|
| `viaNothing` | refused | refused | refused |
| `viaCheck` | loads; `6` | loads | refused: the program writes `viaNarrow` |
| `viaNarrow` | loads; `6` | loads | loads |
| `viaCheckLate` | loads; `inc5` is called with `"junk"` | refused: the check is after the call | refused: `?x` has no proof |
| `viaNarrowLate` | loads; `inc5` is called with `"junk"` | refused: `?y` is new at the call `inc5(?y)` (decision 33) | refused, for the same reason |
| `goCheck` | loads | loads | refused: the program writes `goNarrow` |
| `goNarrow` | refused | loads | loads |

The columns "way 1" and "way 2" are reasoned. Nothing of them is built.

**5. Way 2 as a change of the draft's text** (§3 there).

*Draft now*, the third line of the list of proofs:

> - a value tested by a written check before the call: `SortDomain[X].check(?x)`;

*New:* the line is removed.

*Draft now*, the last sentence of the paragraph on a variable at an untyped column:

> It is passed at a typed position only after a written check.

*New:*

> Its value is passed at a typed position through `narrow`, which gives it to a second, typed
> variable.

*Draft now*, the last sentence of the rule:

> A value with none of these has no proof. The load refuses the clause and names the check to
> write.

*New:*

> A value with none of these has no proof. The load refuses the clause, and says to narrow the
> value.

*Why:* a typed column is then the only thing that gives a variable a type, and no variable
changes inside a body.

The draft's examples that write a check become the forms of §2.25, point 5: `viaSrcChecked`,
`whichC`, `intsC` and `withRed`. Their text is shown before it is written in. *What was done,
2026-12-21: they were written in after the decision, and each is listed old and new in §2.32. One
form of §2.25, point 5 was wrong, and is corrected there (`intsC`).*

**6. What way 2 takes back, and what it costs.**

- A built rule. Today a written check is the proof at a type parameter of the clause (point 3).
  The user approved its sentence in kernel-language §5.3 on 2026-12-19. Under way 2 the proof
  there is a typed column: the head's bound, as today, or `narrow`. The kernel-language file is
  changed when the rewrite is built, and not before.
- The words of five decisions. Decision 6 is, in the user's words, "untyped column with no
  written check -- should be refused at load". Decisions 18, 23, 24 and 26 say that the program
  "writes the check". Under way 2 the program narrows the value instead. What each decision
  refuses stays the same.
- A second variable name at each use. The sign `?:` takes that away. Its exact reading is the
  next question (§2.25, point 6).
- What a written check can do and `narrow` cannot: I found nothing. Each use of a written check in
  the draft has its `narrow` form. A test alone, with no second variable, stays possible:
  `SortDomain[Int64].check(?x)` as a goal, or `narrow[Int64](?x, ?)`.

**7. Recommended: way 2.** One rule: a typed column proves, and nothing else gives a variable a
type. No variable changes inside a body. The load knows no name. Way 1 keeps what is built, and
pays with an order of goals that the load must follow for one more kind of goal.

**8. The question.** Shall a written check stop being a proof (way 2)? Then `viaCheck` is refused
at load, and the program writes `viaNarrow`.

**9. The user's three questions after "way 2" (2026-12-21).** The user answered "way 2", and then:
"one moment", "biut when SortDomain.check is first ?", "Now,  type of x is inferred from check",
"is narrow itself will work?". The answer "way 2" is held until these are answered. Nothing of
way 2 is written into the draft.

*9a. "but when SortDomain.check is first?"* Measured today. The whole file
(`tickets/check-first.anthill`, without its comment lines at the top):

```anthill
namespace m
  import anthill.prelude.{Int64, String}
  import anthill.reflect.{SortDomain}

  rule src2(?x) :- ?x <=> 5
  rule src2(?x) :- ?x <=> "junk"

  -- an operation that says so when it is given a value that is not 5
  operation inc5(y: Int64) -> Int64 = match y
    case 5 -> 6

  rule narrow[A](?x, ?y: A) :- ?y <=> ?x

  -- the check written first
  rule viaCheckFirst(?r) :- SortDomain[Int64].check(?x), src2(?x), ?r <=> inc5(?x)
  rule viaCheckFirstCall(?r) :- SortDomain[Int64].check(?x), ?r <=> inc5(?x), src2(?x)

  -- `narrow` written first
  rule viaNarrowFirst(?r) :- narrow[Int64](?x, ?y), src2(?x), ?r <=> inc5(?y)
  rule viaNarrowFirstCall(?r) :- narrow[Int64](?x, ?y), ?r <=> inc5(?y), src2(?x)

  -- `narrow` on its own
  rule got(?y: Int64) :- src2(?x), narrow[Int64](?x, ?y)
end
```

| clause | the order of its goals | today (measured) |
|---|---|---|
| `viaCheckFirst` | check, source, call | `?r = 6` |
| `viaCheckFirstCall` | check, call, source | `?r = 6`, and `inc5` is called with `"junk"` |
| `viaNarrowFirst` | `narrow`, source, call | `?r = 6` |
| `viaNarrowFirstCall` | `narrow`, call, source | `?r = 6` |

The same at a sort with constructors, whose check is derived (`tickets/check-first-colour.anthill`,
with `Colour` and an operation `code`): the order check, call, source calls `code` with `"junk"`,
and the order `narrow`, call, source does not.

So a check written first is safe in one order and not in the other. In `viaCheckFirstCall` the
check has no value to test when it is reached, so it waits. The call waits too. Then `src2` gives
`"junk"`, and the call runs before the check. Why the written check runs second there, though it
began to wait first, is not traced. The test of a typed column does run first:
`viaNarrowFirstCall`.

What it means for way 1. Way 1 says that a check proves its variable in the goals written after
it. `viaCheckFirstCall` has the check before the call. So way 1 loads it, and it is not sound. Way
1 needs one more rule: a check of a new variable proves nothing. The load cannot know which goal
gives the value, so that rule refuses `viaCheckFirst` too. A check would then prove only in the
order source, check, use.

*9b. "Now, type of x is inferred from check."* Yes. Today the load gives `?x` one type in the
whole clause, and it takes that type from the check, wherever the check is written. That is why
the four orders with a check all load today: `viaCheck`, `viaCheckLate`, `viaCheckFirst` and
`viaCheckFirstCall`. Two of them call the operation with `"junk"`. Under way 2 the load takes no
type from a check. A variable gets a type only from a typed column: of the rule head, or of a goal.

*9c. "is narrow itself will work?"* `narrow` has no check in its body. What tests is the typed
column `?y: A` of its own head: a value that `?y` gets is tested at the moment it gets it
(decision 29). The body's one goal, `?y <=> ?x`, passes nothing at a typed position. So the load
has nothing to prove in `narrow`, and way 2 does not touch it.

Measured today (`tickets/check-first.anthill`):

| query | today |
|---|---|
| `got(?y)` | `?y = 5` |
| `narrow[Int64](5, ?y)` | `?y = 5` |
| `narrow[String]("junk", ?y)` | `?y = "junk"` |
| `narrow[Int64]("junk", ?y)` | refused where the query is loaded: "type mismatch in narrow._1 (rule-column): expected Int64, got String" |

The last line, and `goNarrow` of point 3, are refused for one reason. Today the load infers a type
for `narrow`'s first column from its body, `?y <=> ?x`, as it infers the type of `?x` from a
check. So today that column is an `A`, though the rule head writes no type there. Decision 8
removes this: a column with no written type has no type.

What `narrow` does when its first column has no type can be measured today, with a body that
today's build infers nothing from. The whole file (`tickets/narrow-untyped-first.anthill`, without
its comment lines at the top):

```anthill
namespace m
  import anthill.prelude.{Int64, String}
  import anthill.reflect.{SortDomain}

  rule src2(?x) :- ?x <=> 5
  rule src2(?x) :- ?x <=> "junk"

  -- an operation that says so when it is given a value that is not 5
  operation inc5(y: Int64) -> Int64 = match y
    case 5 -> 6

  rule same(?x, ?x) :- true
  rule narrow2[A](?x, ?y: A) :- same(?x, ?y)

  rule got2(?y: Int64) :- src2(?x), narrow2[Int64](?x, ?y)
  rule via2(?r) :- src2(?x), narrow2[Int64](?x, ?y), ?r <=> inc5(?y)
  rule via2FirstCall(?r) :- narrow2[Int64](?x, ?y), ?r <=> inc5(?y), src2(?x)

  fact vals("i", 1)
  fact vals("s", "a")
  sort Wrap[T]
    rule el(?x: T) :- true
  end
  sort Fwd[E]
    rule goNarrow2(?t) :- vals(?t, ?x), narrow2[E](?x, ?y), Wrap[E].el(?y)
  end
end
```

| query | today (measured) |
|---|---|
| `narrow2[Int64](5, ?y)` | `?y = 5` |
| `narrow2[Int64]("junk", ?y)` | no solutions |
| `got2(?y)` | `?y = 5` |
| `via2(?r)`: source, `narrow2`, call | `?r = 6` |
| `via2FirstCall(?r)`: `narrow2`, call, source | `?r = 6` |
| `Fwd[Int64].goNarrow2(?t)`: at a type parameter of the calling clause | `"i"` |
| `Fwd[String].goNarrow2(?t)` | `"s"` |

No line calls the operation with `"junk"`. So `narrow` works as the draft describes it, once its
first column has no type.

One sentence of the draft is there for `narrow`'s body: a variable that the rule head types keeps
its proof where `<=>` joins it with a variable that has no proof (written beside decision 34).

*9d. Recommended: still way 2*, and now for a measured reason too. A written check does not
protect a call in every order of the goals. A typed column does.

**10. The question again.** Does "way 2" stand: a written check is no proof, and the program
writes `narrow`?

**Decided 2026-12-21: way 2** (decision 35). The user: "yes". The draft is rewritten for it; each
passage, old and new, is in §2.32.


### 2.32 Decision 35 written into the draft: each passage, old and new (2026-12-21)

**What this section is for.** Decision 35 changes every passage of the draft that named a written
check as a proof. In §2.31, point 5, I wrote that the examples would be shown before they were
written in. They follow from decisions 31 and 35 word for word, so they are written in now, and
each is listed here, old and new, to be read at one place. The draft is not approved text: the
approval of the whole text comes after the open points.

Measured: each new example loads and answers on today's build (`tickets/way2-examples.anthill`;
the answers are in `tickets/today.txt`).

| where in the draft | before | new |
|---|---|---|
| "The rule", item 3 | "the load refuses the clause and names the check to write" | "the load refuses the clause, and says to narrow the value (§3)" |
| §3, the list of proofs | the line "a value tested by a written check before the call: `SortDomain[X].check(?x)`" | removed |
| §3, a variable at an untyped column | "It is passed at a typed position only after a written check." | "Its value is passed at a typed position through `narrow`, which gives it to a second, typed variable." |
| §3, a new paragraph | none | "**`narrow` gives a value a type.**": the rule `rule narrow[A](?x, ?y: A) :- ?y <=> ?x`, what each of its two columns does, and "A written check, `SortDomain[A].check(?x)`, is a goal that tests a value. It proves nothing to the load: after it, `?x` has no type, as before." |
| §3, the refusal | "The load refuses the clause and names the check to write." | "The load refuses the clause, and says to narrow the value." |
| §3, the example | `viaSrcChecked`, with a check, "-- loads" | the same clause, "-- refused at load", and `rule viaSrcNarrowed() :- src(?l), narrow[List[Int64]](?l, ?ints), isInts(?ints)`, "-- loads"; `viaSrcNarrowed()` is true |
| §4, `whichC` | `… :- seed(?v), SortDomain[Int64].check(?v), p(?v, ?y)`, and the same at `String` | `… :- seed(?v), narrow[Int64](?v, ?n), p(?n, ?y)` and `… :- seed(?v), narrow[String](?v, ?s), p(?s, ?y)`; the answers stay `(5, "Int")` and `("a", "String")` |
| §4, a written domain at `Figure` | "and need a written check, `SortDomain[Figure].check(?q)`" | "The clause narrows it: `narrow[Figure](?q, ?f)`." |
| §5, `intsC` | `rule intsC(?v) :- seed(?v), SortDomain[Int64].check(?v), isInt(?v)` | `rule intsC(?v) :- seed(?v), narrow[Int64](?v, ?n), isInt(?n)`; the answer stays `5` |
| §8, the table's third row | "no proof: the clause writes the check before the call" | "no proof: the clause narrows the value (§3)" |
| §8, `withRed` | `rule withRed(?c: Colour) :- SortDomain[Pair].check(pair(a: red, b: ?c)), isPair(pair(a: red, b: ?c))` | `rule withRed(?c: Colour) :- narrow[Pair](pair(a: red, b: ?c), ?p), isPair(?p)`; the answers stay `green` and `blue` |
| §8, an operation body | "**An operation body has no place for a written check.**" | "**An operation body has no goals, so it cannot narrow.**" |
| §9, the first point | "…; a written check must still stand before the call it proves a value for." | that clause is removed, and a point is added: "**What gives a value with no type a type: a written check, or a typed column.** … Decided: a typed column, and nothing else; `narrow` is the rule that has one (§3)." |
| §10, point 5 | "A shorter spelling of a written check. …" | "The short sign of `narrow`. …": the sign's reading is not confirmed (§2.33), and the namespace that declares `narrow` is not chosen |
| the changes to 077: 1, 3 and 4 | "the program writes the check", three times | "the program narrows it"; change 4 names `narrow[X](?x, ?y)` |

Three things in it are mine, and not asked:

1. `viaSrcChecked` stays in the example of §3, now as a refused clause. It shows what decision 35
   refuses.
2. `intsC` keeps `?v` in its rule head. The form listed in §2.25, point 5, `rule intsC(?n) :-
   seed(?v), narrow[Int64](?v, ?n), isInt(?n)`, was wrong. There `?n` is a column of the rule head
   with no type. So it is not a new variable at `narrow`'s typed column, and the clause is refused.
3. The draft says "the standard library has this rule", and names no namespace. `anthill.reflect`,
   beside `SortDomain`, would be one place.

Not changed:

- The opening rule's item 5: "a value is walked only where the program writes it: a type on a head
  column, or a written check". It says where a walk runs, and a written check still walks.
- Kernel-language §5.3. It is changed when the rewrite is built.
- Proposal 077 has no sentence that calls a written check a proof (searched 2026-12-21), so no
  seventh change to 077 is needed.


### 2.33 The sign `?:`: its exact reading (asked 2026-12-21; decided the same day: the sign is dropped, decision 36)

**What this section is for.** Decision 31 gives `narrow` a short sign, `?:`. The user's words: "We
can have `?:`  shortcut, or   ` ?x  ?: A`  for check." What the sign means exactly, and where it
may be written, was left for when its text is shown (§2.25, point 6). This section shows it.
Decision 35 came after decision 31: a written check proves nothing. So a sign that only checked
`?x` would not narrow. The sign has to give the tested value, as `narrow` does.

**1. The rule proposed.**

> `value ?: Type` is written where a value is passed, in a clause body or in a query. It is that
> value, tested as the type. It stands for a goal of `narrow` written in front of the goal it is
> in, with a new variable in its place.

**2. The program.** Two rules, each written with `narrow` and with the sign. With `narrow`
(`tickets/sign-base.anthill`, the whole file without its comment lines at the top; its last two
rules are for point 3):

```anthill
namespace m
  import anthill.prelude.{Int64, String}

  rule src2(?x) :- ?x <=> 5
  rule src2(?x) :- ?x <=> "junk"

  -- an operation that says so when it is given a value that is not 5
  operation inc5(y: Int64) -> Int64 = match y
    case 5 -> 6

  rule isInt(?y: Int64) :- true

  rule narrow[A](?x, ?y: A) :- ?y <=> ?x

  -- with `narrow`
  rule viaNarrow(?r) :- src2(?x), narrow[Int64](?x, ?y), ?r <=> inc5(?y)
  rule testNarrow() :- src2(?x), narrow[Int64](?x, ?y), isInt(?y)

  -- for the queries on `?: T`
  rule anyInt(?: Int64) :- true
  rule two(?x, ?y: Int64) :- true
end
```

With the sign (`tickets/sign-in-body.anthill`, the whole file without its comment lines at the
top):

```anthill
namespace m
  import anthill.prelude.{Int64, String}

  rule src2(?x) :- ?x <=> 5
  rule src2(?x) :- ?x <=> "junk"

  -- an operation that says so when it is given a value that is not 5
  operation inc5(y: Int64) -> Int64 = match y
    case 5 -> 6

  rule isInt(?y: Int64) :- true

  -- with the sign
  rule viaSign(?r) :- src2(?x), ?r <=> inc5(?x ?: Int64)
  rule testSign() :- src2(?x), isInt(?x ?: Int64)
end
```

`viaSign` means what `viaNarrow` says, and `testSign` means what `testNarrow` says. In all four
rules `?x` has no type. In `viaSign`, `?x ?: Int64` is the value that `viaNarrow` names `?y`.

| rule | today (measured) |
|---|---|
| `viaNarrow(?r)` | `?r = 6`; `inc5` is not called with `"junk"` |
| `testNarrow()` | true |
| `viaSign`, `testSign` | a syntax error: the sign is not built |

**3. What the two texts mean today** (measured: `tickets/sign-base.anthill`,
`tickets/anon-typed-in-body.anthill`):

| the text | where | today |
|---|---|---|
| `?x ?: Int64` | a rule body, and a query | a syntax error. So the sign takes no meaning away. |
| `?: Int64` | a rule head: `rule anyInt(?: Int64) :- true` | a column with a type and no name; `anyInt(5)` is true |
| `?: Int64` | a query: `two(5, ?: Int64)` | a variable with a type and no name |
| `?: Int64` | a goal of a rule body: `rule viaAnon() :- two(5, ?: Int64)` | refused at load: "rule-body term `typed_var` names nothing" |
| `?x: Int64` | a query: `src2(?x: Int64)` | the type of the query's own variable: `?x = 5` |

**4. What the rule says, point by point.**

- *The sign is a value, and no goal.* `?x ?: Int64` as a goal of its own would only test `?x`.
  After decision 35 a test proves nothing, so it would not narrow. As a value it does: the goal
  around it is passed the tested value.
- *`?x` keeps having no type.* Only `?x ?: Int64` is an `Int64`. So no variable has two types,
  which is what `narrow` was proposed for (§2.25).
- *One meaning in a rule body and in a query.* The query `src2(?x), isInt(?x ?: Int64)` means what
  the body of `testSign` means. `?x: Int64` in a query stays what it is today: the type of the
  query's own variable, as in a rule head.
- *Not written in a rule head, in a fact, or in an operation body.* A rule head writes the type on
  its column, `?y: Int64`. An operation body has no goals (the draft's §8).
- *The value may be any term:* a variable, or a construction, as in the draft's `withRed`:
  `isPair(pair(a: red, b: ?c) ?: Pair)`.

**5. One thing to know.** With nothing in front of it, `?: Int64` keeps today's meaning: a
variable with a type and no name. So in a query, `two(5, ?: Int64)` has two arguments, and
`isInt(5 ?: Int64)` has one. They differ by one comma. The number of arguments differs too, so a
slip is a load error, unless the program has a rule of each size. In a rule body the first is
refused today.

**6. Not offered.** The sign as a check of `?x` in place, `?x ?: Int64, isInt(?x)`, which is one
reading of the user's "` ?x  ?: A`  for check". After decision 35 it would test and not narrow, so
`isInt(?x)` would still be refused.

**7. The question.** Is the rule of point 1 the reading of the sign `?:`?

**Decided 2026-12-21: the sign is dropped** (decision 36). The user: "Let drop  ?:   (I have
thinking,  that ?: is a lexem)". Narrowing is written with `narrow`, by its name. The rule of
point 1 is not taken.


### 2.34 What is left before the approval of the text (2026-12-21)

**What this section is for.** The open questions of the list of 2026-12-21 are all answered
(decisions 31 to 36). Four smaller things are left before the whole draft is put up for approval.
Each is mine, and none is asked without its context. They are asked one at a time.

**1. One sentence the draft does not have: a proven value that `<=>` joins with a new variable,
and a part of a proven value.** Decision 34 says what `<=>` does with a value that has no proof.
The draft says nothing of the other direction. The whole file
(`docs/measurements/060-rewrite/tickets/join-proven.anthill`, without its comment lines at the
top):

```anthill
namespace m
  import anthill.prelude.{Int64, String}

  sort Colour
    entity red
    entity green
  end
  import m.Colour.{red, green}

  sort Duo
    entity duo(a: Colour, b: Colour)
  end
  import m.Duo.{duo}

  operation inc(y: Int64) -> Int64 = y + 1

  rule isColour(?c: Colour) :- true
  rule someDuo(?d: Duo) :- ?d <=> duo(a: green, b: red)

  -- a new variable that `<=>` joins with the result of an operation
  rule twice(?n: Int64, ?z) :- ?r <=> inc(?n), ?z <=> inc(?r)

  -- a part of a value that an earlier goal gives at a typed column
  rule viaDuo() :- someDuo(?d), ?d <=> duo(a: ?a, b: ?b), isColour(?a)
  rule firstOf(?a: Colour) :- someDuo(?d), ?d <=> duo(a: ?a, b: ?b)
end
```

| query | today (measured) |
|---|---|
| `twice(5, ?z)` | `?z = 7` |
| `viaDuo()` | true |
| `firstOf(?a)` | `?a = green` |

What the draft's §3 says of them, read word for word:

- `twice`: at the call `inc(?r)`, `?r` must be proven. `?r` is a new variable, and `<=>` joins it
  with the result of `inc(?n)`. The list of proofs has "the result of an operation with no
  effect", and no line for a variable that `<=>` joins with it. So the text does not say that
  `twice` loads. It must: `?r` is that result.
- `viaDuo`: at `isColour(?a)`, `?a` must be proven. `?a` is a part of `?d`, and `someDuo` gives
  `?d` at a typed column. The list has "or a part of one" only for the clause's own typed columns.

The change:

*Draft now* (§3, the first two lines of the list):

> - one of the clause's own typed columns, or a part of one;
> - a value an earlier goal of the body gives at a typed column of the same type;

*New:* the first line loses "or a part of one", and two sentences follow the list:

> - one of the clause's own typed columns;
> - a value an earlier goal of the body gives at a typed column of the same type;
> - …
>
> A part of a proven value is proven, at the type of its field. `<=>` makes its two sides one
> value: a new variable that `<=>` joins with a proven value is proven.

with `twice` and `viaDuo` as its example.

*Why:* it is how the load types a clause body today (proposal 068), and the text of 060 should
say it beside decision 34, which is the other direction.

The question: shall the draft's §3 say this, so that `twice` and `viaDuo` load?

*The user, 2026-12-21: "Yes". Then, while the two sentences were being written in: "I'm not sure,
that we want to duplicate type deduction here. Il" (the message ends there). Held: nothing of
this point is in the draft. The comparison with the typing that is already written is §2.35.
Decided there (decision 37): the two sentences are not written, and `twice` and `viaDuo` load by
the typing.*

**2. A new variable inside a construction** (my note, §5, item 18).

```anthill
rule mk() :- ?p <=> duo(a: red, b: ?c), isColour(?c)
```

`?p` and `?c` are both new. `?c` stands at a typed field of `duo`. The draft gives a new variable
its exception at a typed column of a rule, where the rule's fill gives it values. At a field
nothing gives it a value. Here the next goal, `isColour(?c)`, does. Where the construction is a
pattern over a proven value, point 1 covers it. I have not worked out one rule for the rest, and
no measurement helps, because the rule is not built. Proposed: a point of the draft's §10, "not
decided", settled when stage S1 of the build counts what the rules refuse. Not asked yet.

*Checked 2026-12-21 against the decisions, after decision 37. It is no open question. Two cases.*

- *The construction, `mk`.* Each position of `?p` and of `?c` declares a type, and none is an
  untyped column. The typing gives both their types. The clause loads, and no rule is needed.
- *A pattern over a value with no proof.* The whole file is
  `docs/measurements/060-rewrite/tickets/field-pattern.anthill`. Its clause `rule viaPattern() :-
  src(?x), ?x <=> square(s: ?n), isInt(?n)` has the shape of `viaPart` in §2.30, point 4, whose
  table says "refused: `?h` is a part of `?l`". The user confirmed that sentence (decision 34). So
  `viaPattern` is refused, and the program narrows the value first: `rule viaNarrowP() :- src(?x),
  narrow[Square](?x, ?y), ?y <=> square(s: ?n), isInt(?n)`. Measured today: both are true.
  Nothing is added to the draft.

*A note for stage S1, mine and not asked.* The sentence of decision 34 refuses some clauses that
pass no wrong value. A value built with `square` always holds an `Int64` at `s`, because each
construction is checked where it is written (measured today: `fact bad(square(s: "junk"))` is
refused at load, `field-junk-fact.anthill`). The count of stage S1 will show how many such clauses
programs have.

**3. Where `narrow` is declared.** The sign is dropped (decision 36), so a program that narrows
writes the name, and imports it. Two places:

| | the import | for it |
|---|---|---|
| `anthill.prelude` | `import anthill.prelude.{Int64, narrow}` | it is an everyday name, and its text uses nothing of `anthill.reflect` |
| `anthill.reflect` | `import anthill.reflect.{narrow}` | it stands beside `SortDomain`, whose check its typed column runs |

Recommended: `anthill.prelude`. Not asked yet.

*2026-12-21: not asked. It stays point 5 of the draft's §10, and is chosen when the rule is
built.*

**4. The size.** A proposal is at most about 2 000 words. The draft has about 4 790, counted
2026-12-21, without the changes to 077:

| part of the draft | words |
|---|---|
| "The rule" | 264 |
| §1 A typed column | 317 |
| §2 A column with no written type | 139 |
| §3 The caller proves what it passes | 1 072 |
| §4 Clauses of one rule at different types | 985 |
| §5 Facts | 162 |
| §6 The rule head as a term | 308 |
| §7 A requirement at a rule's type parameter | 116 |
| §8 A value the program writes | 360 |
| §9 What was weighed | 584 |
| §10 Not decided | 310 |

The draft's own plan was two files: 060 with "The rule", §1 to §3, §5, §7, §9 and §10, and 060.2
with §4, §6 and §8. The first of them would have about 2 960 words. Proposed: three files, each
with its own "what was weighed" and "not decided":

| file | holds | words, about |
|---|---|---|
| 060 | "The rule", §1, §2, §3, §7 | 1 910, and its part of §9 and §10 |
| 060.2 | §4, §5, §6: which clause a goal takes, facts, the rule head as a term | 1 460, and its part |
| 060.3 | §8: a value the program writes, and the written domain | 360, and its part |

060 is then at the limit, so §3 is cut where it says a thing twice. Shown with the approval. Not
asked yet.

*Counted again 2026-12-21, after decision 37. This replaces the table above.* The draft has about
4 900 words. The two files of the draft's old plan would have about 3 180 and 1 800. Three files
hold it with no section cut, and the draft's header now says so:

| file | sections of the draft | words, about |
|---|---|---|
| 060 | the rule, §1, §2, §7, §8 | 1 650 |
| 060.2 | §3 | 1 530 |
| 060.3 | §4 to §6 | 1 910 |

Each count has the file's lines of §9 and §10, and about 120 words of header. The split changes
no sentence of a section. This is mine: the word limit is the repository's rule, and which
section goes where is not a decision of the language.

**5. Then: the approval of the whole text.** In five readings: §2.36.


### 2.35 The draft's list of proofs says the typing a second time (the user, 2026-12-21; decided the same day: way A, decision 37)

**What this section is for.** Point 1 of §2.34 proposed two more sentences for the draft's §3.
The user answered "Yes". Then, while they were being written in: "I'm not sure, that we want to
duplicate type deduction here. Il" (the message ends there). So the "Yes" is not recorded as a
decision, and nothing of point 1 is in the draft. This section shows where the type deduction is
written today, what the draft says a second time, and a text of §3 that says it once.

**1. Where the type deduction is written today.** `docs/kernel-language.md`, §5.3 "Rule". Two
paragraphs, word for word, each cut where `[…]` stands:

> What a rule variable's type is at load is read off the whole clause, as an operation body's
> variables are: one typing over the clause's variables, in any order of its goals, from every
> position that declares a type. These are the head's bound; an operation's parameters and its
> result, in a value slot and as the result column of `f(a₁…aₙ, ?r)`; a constructor's fields and
> its result; an entity goal's fields; a rule goal's columns; and a field read […]

> **The two sides of a `<=>`, `===` or `!==` goal are held to one type** […] So the value a typed
> variable holds in a rule body is of its type, which is what lets a call pass on what the typer
> knows of an argument.

Proposal 068, §3, adds that an operation's call written in a rule body is typed as in an operation
body.

**2. What the draft says a second time.**

| the draft's §3 | kernel-language §5.3 |
|---|---|
| "one of the clause's own typed columns, or a part of one" | "the head's bound"; "a constructor's fields"; "a field read" |
| "a value an earlier goal of the body gives at a typed column of the same type" | "a rule goal's columns"; "an entity goal's fields" |
| "the result of an operation with no effect, at its declared type" | "an operation's parameters and its result" |
| proposed in §2.34, point 1: "A part of a proven value is proven, at the type of its field." | "a constructor's fields and its result"; "a field read" |
| proposed in §2.34, point 1: "a new variable that `<=>` joins with a proven value is proven" | "The two sides of a `<=>` … goal are held to one type" |

One line of the draft's list is not in §5.3: "a value the program writes there, if the type's
check holds of it when the load runs it". It is this proposal's own, and the draft's §8 says it
in full.

Each gap I found in the draft's list was a thing the typing already does: the two sentences of
§2.34, point 1, and the construction of point 2 (`?p <=> duo(a: red, b: ?c)`, where the typing
gives `?c` the type of the field). A second list has to be kept equal to the first by hand.

**3. Three ways.**

| way | the draft's §3 | `twice`, `viaDuo` (§2.34, point 1) |
|---|---|---|
| A | has no list. One sentence says that a value is proven at the type the clause's typing gives it, and points to kernel-language §5.3. The section keeps the rules that are this proposal's own (point 4). | load: the typing gives `?r` and `?a` their types |
| B | keeps its list of four lines, and gets no new sentence | the text does not say |
| C | keeps its list, and gets the two sentences of §2.34, point 1. This is what the "Yes" was given to. | load: the list says so |

**4. What is this proposal's own in §3.** It stays in each way.

- A variable at an untyped column has no proof, wherever that goal is written (decisions 6 and
  28). This is not the typing's rule. The typing alone gives `?l` of `rule viaSrcLate() :-
  isInts(?l), src(?l)` the type of `isInts`'s column. This rule is what refuses the clause.
- The same for what `<=>` joins with such a variable (decision 34).
- A variable that the rule head types is proven in the whole body (decision 30).
- A new variable is not passed to an operation (decision 33).
- `narrow` gives a value a type, and a written check gives none (decisions 31 and 35).
- A value the program writes is checked when the load runs (the draft's §8).

**5. Way A: the text.** Six passages of the draft's §3 change. The examples do not.

(a) The opening.

*Draft now:*

> In a clause body, the load proves each value passed at a typed position. A value is proven if it
> is one of these:
>
> - one of the clause's own typed columns, or a part of one;
> - a value an earlier goal of the body gives at a typed column of the same type;
> - a value the program writes there, if the type's check holds of it when the load runs it (§8);
> - the result of an operation with no effect, at its declared type.

*New:*

> In a clause body, the load proves each value passed at a typed position. The proof is the typing
> of the clause. The load types a clause as it does today (kernel-language §5.3): one typing over
> the whole clause, from every position that declares a type. A value is *proven* at a type if
> that typing gives it the type. This proposal changes one thing in the typing: a column with no
> written type declares none (§2). It adds the rules of this section. A value the program writes
> is checked too, when the load runs (§8).

*Corrected 2026-12-21, before the approval of §3:* the last three sentences. See §2.36, reading 2,
(1).

(b) In "A variable at an untyped column has no proof."

*Draft now:* "The second line above does not hold for it."

*New:* "It has none even where another goal has it at a typed column."

(c) In "A variable that the rule head types is proven in the whole body."

*Draft now:* "That is the first line above."

*New:* the sentence is taken out.

(d) The new variable.

*Draft now:* "At a typed column of a rule it needs no proof, if no goal has it at an untyped
column: the rule's fill gives it values."

*New:* "At a typed column of a rule it has the column's type, and the rule's fill gives it
values."

*Taken back 2026-12-21, before the approval of §3:* the pushed sentence stands again. See §2.36,
reading 2, (2).

(e) In "`narrow` gives a value a type."

*Draft now:* "After the goal, `?y` is proven an `A`, by the second line above."

*New:* "After the goal, `?y` is proven an `A`: it stands at a typed column."

(f) Before the example.

*Draft now:* "A value with none of these has no proof."

*New:* "A value that the typing gives no type has no proof."

*As written into the draft, 2026-12-21:* "A value with no proof is not passed at a typed
position." This differs from the line above. The line above, read with the sentence after it
("The load refuses the clause"), says that a clause is refused for any value with no type. That
is wrong: `?l` of `viaSrcNarrowed` has no type, and the clause loads. A clause is refused where
such a value is passed at a typed position.

**6. What way A does to the points of §2.34.**

- Point 1: nothing is added to the draft. `twice` and `viaDuo` load, by the typing.
- Point 2, the construction `rule mk() :- ?p <=> duo(a: red, b: ?c), isColour(?c)`: it loads, by
  the typing. `?c` is a `Colour` at the field and at `isColour`'s column. No rule is needed.
- Point 2, what is left: a pattern over a value with no type. It is one program,
  `docs/measurements/060-rewrite/tickets/field-pattern.anthill`, with `rule viaPattern() :-
  src(?x), ?x <=> square(s: ?n), isInt(?n)`. Measured today: `viaPattern()` is true, and so is
  `viaNarrowP()`, which narrows `?x` first. It is asked next, on its own, with its program. Not
  asked here.

**7. What way A costs.** A reader of 060 must know the paragraph of kernel-language §5.3. And
two sentences of that paragraph change when the rewrite is built:

- "A rule goal reads the callee's columns as the callee's clauses type them, the same for a
  written and an inferred column". After the rewrite a column has the type its rule head writes,
  and no other (the draft's §2, decision 8).
- "A variable no position types stays open, and a call at it is dispatched by the value when it
  runs." After the rewrite such a variable is not passed at a typed position (decision 17).

`docs/kernel-language.md` is not changed now. It changes when the rules are built.

**8. What I recommend.** Way A. One place says how a type is found. The draft gets shorter. A gap
between two lists cannot open again.

**9. The question.** Is way A what you mean: the draft's §3 has no list of its own, and points to
the typing of kernel-language §5.3?

**Decided 2026-12-21: way A** (decision 37). The user: "ok". The six passages of point 5 and a
line in §9 are in the draft.


### 2.36 The approval of the text: five readings (2026-12-21)

**What this section is for.** The questions of the list of 2026-12-21 are answered (decisions 31
to 37). What is left of stage S0 is the approval of the text. The draft has about 4 900 words, too
many for one reading. It is read in the order of the file, in five readings. This section says
what each reading holds, and keeps what the user answers.

The text is `docs/design/060-draft.md`. Nothing of it is in `docs/proposals/` until all five are
approved.

| reading | what is read | words | the user's answer |
|---|---|---|---|
| 1 | "The rule", §1 "A typed column", §2 "A column with no written type" | 740 | approved 2026-12-21: "yes, approved" |
| 2 | §3 "The caller proves what it passes" | 1 140 | asked 2026-12-21 |
| 3 | §4 "Clauses of one rule at different types", §5 "Facts", §6 "The rule head as a term" | 1 480 | |
| 4 | §7 "A requirement at a rule's type parameter", §8 "A value the program writes", §9 "What was weighed", §10 "Not decided" | 1 450 | |
| 5 | the six changes to proposal 077, after §10 | 1 080 | |

**Reading 1: what changed in it since the text was pushed** (commit 5586fa5f9, 2026-12-21; read
off `git diff`). One sentence of the text, and the note on size in the header. The sentence is
listed, old and new, in §2.32.

| where | pushed | now | decision |
|---|---|---|---|
| "The rule", item 3 | "If nothing proves it, the load refuses the clause and names the check to write." | "If nothing proves it, the load refuses the clause, and says to narrow the value (§3)." | 35 |
| the header, "Size" | two files | three files, with their word counts | §2.34, point 4 |
| §1, §2 | | no sentence changed | |

**The question of reading 1.** Is the text of "The rule", §1 and §2 approved as it stands?

**Approved 2026-12-21.** The user: "yes, approved".

**Reading 2: §3.** Before it was asked, §3 was read once more against §4 to §6, and two sentences
written the same day for decision 37 were corrected. Both are shown to the user as old and new
with the question.

(1) The opening.

*As written for decision 37:* "This proposal changes one thing in the typing: a column with no
written type declares none (§2). It adds the rules of this section. A value the program writes is
checked too, when the load runs (§8)."

*Now:*

> This proposal changes what the typing reads of a rule that a goal calls. It reads the types that
> the heads of the rule's clauses write, and nothing else. A column with no written type declares
> none (§2). Where the clauses write different types at a column, the goal takes the clauses that
> apply to it (§4).
>
> The rest of this section is what this proposal adds to the typing. A value the program writes is
> checked too, when the load runs (§8).

*Why:* "one thing" was wrong. §4 changes the typing too: kernel-language §5.3 says today that "a
column's type is the join of its clauses'", and §4 has the goal take the clauses that apply.

(2) The new variable.

*As written for decision 37:* "At a typed column of a rule it has the column's type, and the
rule's fill gives it values."

*Now, the sentence as it was pushed:* "At a typed column of a rule it needs no proof, if no goal
has it at an untyped column: the rule's fill gives it values."

*Why:* the pushed sentence names no list, so decision 37 did not ask for a change. And the
changed one was wrong where the clauses of a rule write different types at the column. §4 says
that `?x` in the goal `p(?x, ?y)` "is new and has no type", and is matched with both clauses of
`p`.

**The question of reading 2.** Is the text of §3 approved as it stands?


## 3. What becomes problematic

Each item gives the program, what it answers today (`today.txt`), and what it does under the
redesign.

**3.1 An untyped rule stops generating (both readings).** Today `lens(?n)` answers 1, 2, 3, …,
because `firstOf`'s inferred `List[T = E]` fills the open tail (§1.3). Under the redesign `firstOf`
runs nothing. `lens` then answers as `lensC` does today: one conditional answer, `List.length`
waiting on the tail. A program that relied on an untyped rule generating values changes its
answers. How many tests do so is not counted yet: the census needs the rule built behind a switch.

Generation is lazy. The user asked: "what means generation -- eager stream or lazy stream? Infinite
lazy stream is possible, but what is step-limit?". A search is a stream: each answer is computed
when its reader asks for the next one. A fill lists values in rounds by size, so a reader can take
part of an infinite domain. `rule lensL(?l) :- firstOf(?l, hr)` lists `[hr]`, then `[hr, hr]` and
`[hr, hg]`, then the four lists of three elements, and so on. Measured from an operation
(`lazy.anthill`): `lensL.takeN(5)` reads 5 lists and `lensL.takeN(3000)` reads 3 000, in 0.73 s
with the stdlib load.

Three limits stop a search:

- **The reader's count.** This is the CLI's `--max-results` (default 100, `0` for none), or an
  operation's `takeN(n)`. It counts distinct answers: equal answers are merged
  (`ResolveConfig::dedup_answers`, on by default).
- **`--max-steps`, the fuel of the whole search.** By default it allows at most 10 000 000 steps
  across every branch. It stops a search that keeps working without reaching the next answer its
  reader asked for. When the fuel runs out the search stops, and every answer it did not reach is
  UNDECIDED.
- **`--max-depth`, how deeply a goal may nest.** The default is 100.

`lens(?n)` stopped on the fuel, not the count. Its answer is a length, but the fill lists every
content: the 2^(k−1) lists of length k all give one answer, `?n = k`. So each new answer costs
twice the lists the last one did. Asked for 100 answers, the default run gave 19 in 39 s on the
debug CLI, then "search stopped at --max-steps; a missing answer is UNDECIDED". With
`--max-results 5` it gave 5 answers in 0.55 s, "5 solution(s) shown — more exist". So the problem
is not that the stream is infinite. It is that the stream is hidden, and that it lists values the
rule never reads.

**3.2 A citation that fixes nothing (reading A, as stated).** `lenAll(?n) :- len(?l, ?n)` is
refused today, because nothing fixes `len`'s `T`. Suppose reading A passes a `SortDomain[U]` for
each parameter: then `lenAll` stays refused, since there is no `U` to pass. Suppose instead a
domain is passed only where the rule's body uses one: `len`'s body uses none, so `lenAll` loads.
Under reading B, it loads.

**3.3 A relation whose clauses hold values of two types (both readings).** The program: `fact
anyL("i", [1, 2])`, `fact anyL("s", ["a"])`, and `rule atI(?t) :- anyL(?t, ?l), isI(?l)`, with
`rule isI(?l: List[T = Int64]) :- true`. Today `atI(?t)` answers `"i"`: `isI`'s check in front
refutes `["a"]`. Under rule 6 it is refused at load until it writes the check:
`rule atI(?t) :- anyL(?t, ?l), SortDomain[T = List[T = Int64]].check(?l), isI(?l)`. This is the
2026-12-19 rule for a clause's type parameter (`go2`), now at any type.

**3.4 An untyped rule handing its column to a typed rule (reading B).** `rule viaIsI(?l) :-
isI(?l)`. Today `viaIsI([1, 2])` answers true, and the query's typing refuses `viaIsI(["a"])`.
Under reading A, `viaIsI`'s column is a `List[Int64]` by its typing. Nothing runs in `viaIsI`, and
its callers are typed against that column. Under reading B, `viaIsI` is refused at load until it
writes the check or the type. So is every untyped rule that hands a head variable to a typed rule.
The load refuses it even where callers only ask for values: over `rule colour(?x: Colour) :- true`,
`rule anyC(?x) :- colour(?x)` is refused, though `anyC(?x)` hands `colour` no value. The load
cannot tell whether a caller will hand `anyC` a value (`anyC(red)`) or not.

Today `anyC(?x)` takes 49 steps for its three colours, where `outer(?x)`, which writes the type,
takes 19 (`modes.anthill`). `anyC`'s column is of §1.3's second kind, so it checks each value
`colour`'s fill gave. Under the redesign that check goes.

**3.5 An untyped rule handing its column to an operation (reading B; decided: a typed position,
§2.1 decision 9).** Is an operation's parameter a typed position, where the caller must prove the value?
Measured today (`ops.anthill`, `ops-via.anthill`):

```anthill
rule len(?l, ?n) :- List.length(?l, ?n)
rule viaLen(?n) :- len([1, 2, 3], ?n)
fact anyV(5)
fact anyV([1, 2])
rule lenV(?n) :- anyV(?v), List.length(?v, ?n)
rule lenVia(?n) :- anyV(?v), len(?v, ?n)
```

| query | answers today |
|---|---|
| `len([1, 2], ?n)` | `2` |
| `len(5, ?n)` | refused by the query's typing: "expected List[T = ?T], got Int64" |
| `len(?l, ?n)` | refused: "the type of `len`'s column `_1` is left open at this goal" |
| `viaLen(?n)` | `3` |
| `lenV(?n)` | `2`, and a conditional answer: `List.length` raised `match_failed` on `5`, with the warning "An empty answer set here is NOT a refutation" |
| `lenVia(?n)` | the load refuses `lenVia`: `len`'s column is left open at the goal |

Today `len`'s column has the type its body gives it, `List[T = ?T]`, so the load checks its callers.
Under reading B it has none. Two answers:

- **A typed position.** `len` is refused until it writes its column's type:
  `rule len[E](?l: List[T = E], ?n) :- List.length(?l, ?n)`. Then `len(5, ?n)` and `len(?l, ?n)` are
  refused at load, as today. `lenV` is refused until it checks: `anyV(?v), SortDomain[T = List[T =
  Int64]].check(?v), List.length(?v, ?n)`, which answers `2`. Every rule that hands a head variable
  to an operation writes that variable's type. How many rules that is, is not counted.
- **Not a typed position.** `len` loads as it is. `len(5, ?n)` loads too, since under reading B its
  column has no type, and fails when it runs, as `lenV` does today: `match_failed`, a conditional
  answer. A load error of today becomes a run-time one.

**3.6 A host's result (reading A).** A host operation `junk()` is declared to return
`List[T = Int64]`, but returns `cons(head: 5, tail: "junk")`. Today `memX(5, junk())` is refuted
by `memX`'s column check (kernel-language §5.3).

- Under reading A, a result at its declared type is a proof. Nothing checks it, and `memX`
  answers true.
- Under reading B, `memX` must write its check, and the junk is refuted there.

This is open point 2 of the 077 record.

**3.7 What a query or a clause writes is typed at load (both readings).** The query typing refuses
`viaIsI(["a"])`: "type mismatch in cons.head (entity-field): expected Int64, got String". So a
value written in a query or a clause never needs a walk at run time. Only two sources give a value
without a proof:

- a relation whose clauses hold two types (3.3);
- a host (3.6).

**3.8 A written walk still takes a search level per element (both readings).** A typed head's fill
over a relation with two types walks the list: `listI` over the facts `srcF`, in the 077 record. At
the default depth limit, a list of 99 elements is undecided. So rule 5 needs WI-20261208-JPR49.
Under reading A, `src`'s literal list walks nothing, and neither does `listI` over `src`.

**3.9 A check that cannot be written (both readings).** A written check at `Set`, `Map` or `Stream`
is refused at load today ("has no domain"). Under rule 6, take a value of one of those types that
comes from a relation with two types. There is no check to write for it, so the clause cannot
load until those types have one. This is 077's question 9, and open points 4 and 5 of the record.

**3.10 Inference decides what a caller passes (reading A).** `firstOf` and `firstC` differ by one
goal, and their typing differs: `List[T = E]` and `List[T = Hue]`. Under reading A, that changes
what a caller must fix and pass. Today it also changes what runs: one generates, one waits.

**3.11 A dictionary per parameter per call (reading A, as stated).** Every call of a generic
untyped rule passes a `SortDomain[U]`, including each recursive call of `mem` and `append`. The
cost is not measured. Today the first kind of §1.3 already does this.

**3.12 A domain smaller than its type (both readings).** `Hue`'s written domain leaves out `hb`,
which is a `Hue`. Today a literal is a proof only at a sort whose domain is derived from its
constructors, so `rule litQ() :- isHue(hb)` runs `isHue`'s check and answers nothing
(`callside.anthill`). The redesign keeps that rule. A literal or a fact at a written domain is
then a value nothing proves: the load refuses it, or tests it at load, since it is ground (§2.4,
open point b). This is open point 3 of the 077 record.

## 4. Found on the way

`p` answers at two instances, where kernel-language §8.1 says one (`same.anthill`):

```anthill
fact holder(h: wrap(inner: 1))
fact holder(h: wrap(inner: red))
rule p(?w, ?x) :- holder(h: ?x), ?z <=> same(a: ?w, b: ?x)       -- entity same(a: T, b: T)
rule p2(?w, ?x: Wrap[T = ?e]) :- holder(h: ?x), ?z <=> same(a: ?w, b: ?x)
```

`p(wrap(inner: red), ?x)` answers `wrap(inner: 1)` and `wrap(inner: red)`. So it builds
`same(a: wrap(inner: red), b: wrap(inner: 1))`, a value of no type. `p2` answers `wrap(inner: red)`
alone.

§8.1 says: "cited as `p(wrap(red))`, has the one solution at `Colour`, as the clause with both
columns written `Wrap[T = ?e]` has". The test `an_inferred_column_is_checked_as_a_written_one`
(`wi_0rrqp_clause_typed_through_constructor_test.rs`) drives `p2` and `p3`. Its comment says the
inferred `p` "is refused there as fixing no type". Yet `p` loads, both from a query and with an
operation that cites it (`same-op.anthill`). Not looked into further. Under rule 6, `p` is refused
at load: `holder` holds two types (3.3).

The discrimination tree is an index in one order of a term's arguments (§2.9, "The work of one
lookup"; `forms-of-head/cost/times.txt`, `plain-given-first` and `plain-given-second`). Over 2000
facts `h(i, k)`, the goal `h(?a, k)` takes 0.36 milliseconds, and `h(k, ?a)` over `h(k, i)` takes 3
microseconds. Nothing about types. Not looked into further; no ticket.

## 5. Not decided

Decided since this list was first written: reading B (§2.1, decision 8), so the question under
reading A is gone; and an operation's parameter is a typed position (decision 9).

The form of a typed head is decided too (decision 13). What it leaves open is §2.10, point 9; items
1 to 3 here are from that list.

1. Decided by decision 17: no value's constructor is read, and no fact passes its type on. Decided
   before it: a fact's `types(…)` (decision 14), and one form for every clause (decision 15).
2. A clause at a sort that other sorts refine, or at a sort with no constructors such as `Stream`:
   how a goal whose type the load knows reaches it (§2.10, point 9). Decided by decision 24
   (§2.21, way 1): a goal that knows only the wider sort is refused at load where a clause is at
   the narrower one.
3. Gone with decision 17: two clauses at types that share a constructor. The load knows the
   argument's type, or refuses the call.
3a. The hash as an optimization, a separate question (the user, 2026-12-20): whether a clause is
   found by the goal's `GoalKey` where its argument types are ground (§2.9, "One step for the
   argument types").
4. Decided by decision 21 (§2.16): a host operation's result is proven at its declared type. A
   debug switch, off by default, tests each host result.
5. Decided by decision 23 (§2.20): a type is its check, and the load runs the check on each value
   the program writes. A sort may write its domain. Decision 22 is taken back. This closes 3.12
   and §2.4's open point b.
5a. A refined type over another sort (`OddInt` over `Int64`, §2.20): a proposal of its own, later.
5b. An operation body that builds a value of a sort with a written domain from a variable part:
   decided by decision 25 (§2.22). Refused at load for now. The lasting answer is a constructor
   with a proof, proposal 072; the note is on its ticket, WI-20261017-WPBXQ. Whether the
   hand-written block at a sort with constructors is refused too until 072 is built: decided
   2026-12-20, "reading 1" (§2.22, point 8): it is not; only the operation is refused. This line
   still said "open" on 2026-12-21, and I listed the point to the user as open by mistake. The
   user's "4 - yes" to that row, which was worded as an either-or, changes nothing.
5c. `enum Circle requires Shape` says every `Circle` is a `Shape`, and `Shape`'s written domain
   lists one circle (§2.18). It follows from decisions 7, 23 and 24 (decision 26; §2.18, point 6):
   the written domain decides, and a `Circle` passed at `Shape` needs a written check.
6. How many programs of the stdlib, the examples and the tests the rules refuse. This needs
   the rule built behind a switch.
7. Decided by decision 18: a fact with no declared type is untyped (§2.13).
8. Decided by decision 20 (§2.15), and taken back by decision 30 (§2.28): a variable that the
   rule head types is proven in the whole body.
8a. Whether the load leaves out the test of the fill after the body, where the body has proven the
   value already (§2.15, point 6). It saves a second test, and no answer changes by it. So it is a
   choice of the implementation, not of the language.
9. The explicit bridge (§2.14): reading confirmed; its design is a proposal of its own, later.
10. A shorter spelling of a written check (§2.24): the type on the variable at the goal,
   `src(?l: List[Int64])`, as a query reads it today, or a short relation of the standard library.
   Asked 2026-12-20; not decided. The user's `narrow[A](?x, ?y: A)` (§2.25, 2026-12-21) is such a
   relation, and needs no addition to the decided rules; asked there. Decided by decision 31:
   `narrow`, with the short sign `?:`.
11. Decided by decision 28 (§2.26, point 6): the order of a typed goal and an untyped goal on one
   variable does not decide. Both orders are refused.
12. The draft's sentence on a variable that no earlier goal binds, at an operation's parameter
   (§2.26, point 2): corrected in the draft 2026-12-21 (§3 there).
13. Decided by decision 29 (§2.27, point 6a): a value that a typed column gets is tested at the
   moment it gets it; the fill lists after the body. Before it: withdrawn 2026-12-21 for the
   program of §2.26, point 5, where my claim was wrong, and asked again with the program of
   §2.27, point 3, where it is measured.
14. Decided by decision 28: the rule that refuses a typed goal on a variable that an untyped goal
   of the same body has, wherever that goal is written (§2.26, point 6).
15. An operation written in front of the goal that gives its argument. With an untyped source and
   a check written after the call (`lenCheckSrc`), decision 28 refuses it. With a typed goal as
   the source it loads, today too, and its run calls the operation with a wrong value (§2.27,
   point 4). Decided by decision 33 (§2.29, way 1): the load refuses the call.
16. `narrow` (item 10): one of its arguments, that no order of goals can make a clause unsound, is
   measured wrong for one order (§2.27, point 5); decision 33 refuses that order at load.
   `narrow` itself is decided (decision 31). Whether a written check stays a proof once `narrow`
   is there: decided by decision 35 (§2.31, way 2): it does not.
17. Decided by decision 30 (§2.28): a typed column of the clause is not refused after an untyped
   goal has it. Its value is tested at the moment it gets it (decision 29).
18. A new variable at a typed field of an entity, in a term that `<=>` builds: `?p <=> pair(a: red,
   b: ?c)` with `?c` new. The draft's §3 names an entity's typed field a typed position, and
   gives a new variable its exception only at a typed column of a rule. My note, 2026-12-21; not
   examined and not asked. Proposed in §2.34, point 2: a point of the draft's §10. Checked
   2026-12-21: the construction loads by the typing (decision 37), and a pattern over a value with
   no proof is decision 34's `viaPart`. No open question; nothing added to the draft.
19. The exact reading of the sign `?:` (decision 31). Asked 2026-12-21 in §2.33. Decided by
   decision 36: the sign is dropped.
20. The namespace of the standard library that declares `narrow`. Not chosen. The two places are
   in §2.34, point 3. Not asked: it stays point 5 of the draft's §10, chosen when the rule is
   built.
21. A new variable that `<=>` joins with a proven value, `?r <=> inc(?n), ?z <=> inc(?r)`, and a
   part of a proven value that an earlier goal gives. The draft has no sentence that says they are
   proven; decision 34 says the other direction only. Asked 2026-12-21 in §2.34, point 1, with its
   program. The user: "Yes", and then "I'm not sure, that we want to duplicate type deduction
   here." §2.35 shows that kernel-language §5.3 already says both. Decided by decision 37: the
   draft's §3 points to that typing and has no list of its own.
22. The size of the draft, and the split into three files (§2.34, point 4). Counted 2026-12-21;
   the plan is in the draft's header. Mine, not asked.
23. The approval of the text, in five readings (§2.36). Reading 1 asked 2026-12-21.
