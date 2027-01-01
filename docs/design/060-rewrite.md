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
    decision 20 (§2.28; decision 30). *Its wording is corrected by decision 38: only a value
    that nothing proves is tested, and before the typed variable gets it.*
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
38. Only a value that nothing proves is tested, and it is tested before the typed variable gets
    it (§2.37; the review of proposal 077, `docs/design/077-review-after-060.md`, section 5,
    "way 2"). The user, 2026-12-21: "way 2.  but I think we decise this when moving check to
    call-side.  Why this  question is again here?" And: "in proposal 60,  we move call of check to
    the situation, when we pass untyped value to clause, that require typed arguments". It is
    decision 7, kept whole: nothing stands in front of a body. The question was there again
    through my wording of decision 29. "A value that a typed column gets is tested at the moment
    it gets it" tests a value that typed code gives too, and so put a check in front of the body
    of the rule that is called. What decision 29 is for stays: no goal is given a value of another
    type. Applied to the draft 2026-12-21, after the user's "yes": the fourteen passages of §2.37,
    point 5.
39. The fill does not walk a value, and for a variable that has a value it does nothing (§2.39).
    The user, 2026-12-22: "When we discovered, that fill walk the code value,  we reorganize 060,
    that any typed value is checked,  so the next step - is remove walking of the value from fill".
    And: "And for alread filled logical variable -  fill should be noop". It is what the rewrite
    was started for. The review of 077 had this point as its finding 4 and did not ask it. Not
    applied to the draft yet. The texts of §2.39, point 6, and §2.40, point 13, were written for
    a fill at each column: decision 40 takes that away, so they are written again when §2.42 is
    decided.
40. The fill moves up, as the check did: a rule has no fill for its columns (§2.41, points 9
    and 10). The user, 2026-12-22: "So,  the idea is moving fill up,  in the same way,  as
    previous rewrite moved check up?   I.e. rule have no checks and fills for input,  but instead
    when logical variable instantiated,  fill is generated at the end of scope?" And, to "Is this
    the direction": "So, when we type query,  we add fill at the end of the query.  Ok.  lets try
    this way". It is a direction to try, and no text of the draft is written for it yet. It
    takes back, for the fill, "the column's fill gives it each value" of the approved rule, item
    1, and decision 7's "only the fill after its body". Where the fill runs for a variable that
    a rule passes up to its caller is §2.42 to §2.44: asked, and not answered with a yes or a
    no. The user works from §2.44's rule (§2.45, point 1), and later the same day: "So, we
    should add fill also at the end of 'forall' scope" (§2.46: one rule for every scope, and a
    `forall` owns no variable that can be listed).
41. A part with no value, in a value that came from untyped code, is listed at the end of the
    clause in which a typed variable gets that value (§2.45, points 6 to 11: way 1). The user,
    2026-12-22: "way1 - but it works now only because fill do deep-walk. (which we want to
    eliminate)". Over `rule srcOpen(?r) :- ?r <=> [true, ?]` and `rule ownOpen(?l: List[Bool])
    :- srcOpen(?l)`, `ownOpen(?l)` answers `[true, true]` and `[true, false]`, as today. An
    earlier "ok, here agree with 1" was taken back the same day ("I answered by mistake").
    How it is built with no fill that walks is §2.45, point 11: asked, and not answered yet.
42. The list of the parts with no value is an argument that the program writes (§2.45, points
    15 and 17: V2). The user, 2026-12-22: "I think we should have V2 as variant which is easy to
    debug and change nothing in language." The rule that takes a value from untyped code into a
    typed variable has a column for the list, and `fillEach` is a rule of the library, which the
    program calls where the parts are to be listed. Typing adds no column and no goal for them
    at such a goal. Before it the user took the check that gives the list as the way to build
    way 1 ("fillEach receive a list of values"), with the list an Anthill `List` of pairs, the
    variable and its domain ("Ok,  optimization we can do later.", "So open should be not
    variables,  but pairs (var, domain)"). Whether the two-argument `narrow` of decision 31
    stays beside the three-column rule is §2.45, point 17: answered by decision 43.
43. `narrow` is the rule with the column for the list, and a two-argument rule that also lists
    is named for what it does (§2.45, point 18). The user, 2026-12-22, to a way that kept the
    name `narrow` for the two-argument rule: "But in this case,  narrow is not narrow and should
    name like narrowAndFill". As read, and asked back: `narrow[A](?x, ?y: A, ?open)`, and in the
    library `rule narrowAndFill[A](?x, ?y: A) :- narrow[A](?x, ?y, ?open), fillEach(?open)`. It
    changes decision 31, which has `narrow` with two columns. The reading is confirmed (the
    user, 2026-12-22: "yes, lets go in this way").
44. The first line of the draft's rule, and its item 1 as the two items "The type tests" and "The
    type lists", are approved as §2.48, point 13 words them. The user, 2026-12-22, to the first
    line: "better say - can add (because if all typed - goals are not added). and in 3 kind of
    goals, add "described below"", and to the two items: "ok.  Maybe better add example in spec".
    Applied to the draft, with an example under the rule (§2.48, point 16), which the user
    approved the same day ("yes"). §1 of the draft is rewritten for it and approved too (§2.48,
    point 17: "yes"). §2 to §10 of the draft are not rewritten for it yet.
45. A cut receives the first result. In front of each cut, the translation adds a `fill` goal for
    each typed variable that a goal written before the cut has, a typed variable of the rule
    head too (§2.48, point 20: way B). The user, 2026-12-22: "The work of cut is to receive first
    result.", "This is simple semantics, which is understable.", "With A,  the work of cut is
    unclear -- it is not first result.  But it it is not mean trim something well-defined,  how
    to use it at all?", and to the rule as written out: "yes". It is the one exception to "a rule
    has no fill for its columns" of decision 40, and it carries the user's amendment of
    2026-12-10 (proposal 077, open question 8) into the new translation. `rule firstBool(?b:
    Bool) :- anyBool(?b), !` answers `true`, as today's build does. Claude had recommended the
    way with no exception, and took it back.
46. A new variable gets its type from the column. If the clauses that apply write different
    types at that column, the variable has no one type, and the load refuses the rule or the
    query that has the goal. The program writes a clause for each type, and in each it passes the
    variable through `narrowAndFill` in front of the goal (§2.48, point 22: way A). The user,
    2026-12-22: "I can'tinderstand why write a body.  Exists general rules for call of untyped
    goals from typed via narrow.  Why this not work?", and to the sentence, 2026-12-23: "Ok". So
    the translation writes no copy of a body, and no clause keeps a fill for such a column. It
    replaces the last sentence of decision 11, "An unbound value reaches every clause, and each
    clause's fill gives values of its own type". Over `rule item(?x: Colour) :- true` and `rule
    item(?x: Bool) :- true`, the query `item(?x)` is refused at load, and `rule itemAny(?v) :-
    narrowAndFill[Colour](?v, ?c), item(?c)` with a second clause at `Bool` answers the five
    values. `itemAny` is the bridge of decision 19, written by hand.
47. The `fill` goal of a variable stands at the end of the variable's scope, and a side of `|`
    is a scope: a variable that is written only inside a `|` has its `fill` goal at the end of
    the side that writes it (§2.48, point 26, item 6). The user, 2026-12-23: "6 - at the end of
    scope.  If variable scope only inside |, than at the end of it's conjuction segement". It is
    what §2.46, point 5, found by hand: with the goal at the end of the body, the side that does
    not write the variable leaves it with no value, and the goal gives it values without end.
    The text for the draft is §2.48, point 27, approved the same day ("ok") and applied. With
    it: a variable that two sides write, and nothing outside the `|` writes, has the goal at the
    end of each of the two sides; a variable that is also written outside the `|` has the body
    as its scope.
48. The new text of 060 is one file, and ~2 000 words is a soft limit: the size of a proposal is
    proportional to the functionality that it supplies (§2.48, point 32). The user, 2026-12-23,
    to "five files, as the rule says, or one file of about 7 550 words?": "I think we can have
    one file.  In guidelines,  we can update, that the size will be proportioanl for the
    functionality supplied.  The main issue why limit exists, that some proposals contains many
    text, which does not understanding and citing tickets or just words which are not needed.
    Let say, that '2000'. is a 'soft limit'." CLAUDE.md's rule on the size of a proposal is
    rewritten for it the same day, and the plan of three files is taken out of the draft's
    header.
49. An argument whose type is a type parameter of its own clause is case 3 at a column of another
    type: the load refuses the clause, and the choice among the clauses of the rule that is called
    is not made for each citation of the clause (§2.48, point 34; §2.36, reading 3). `rule
    viaT[T](?x: T, ?y: String) :- p(?x, ?y)`, over `p` at `Int64` and at `String`, is refused.
    Where the rule that the goal calls has the type parameter, the goal fixes it, and the column's
    type is compared as fixed. The user, 2026-12-23, to "shall the two passages of §4 read so?":
    "ok", and to the sentence corrected with reading 3: "ok". The reasons shown with it:
    kernel-language §5.3 ("The parameter is rigid in the rule's body"), which this proposal does
    not change (decision 37), and the user's "Now, typing of rule is independend from each other."
    (2026-12-21).

50. Decision 49 holds for proposal 060.1's own example too (§2.48, point 37;
    `docs/design/060.1-review-after-060.md`, section 2: way A). `rule tag[T](?x: Wrap[T]) :-
    holder(h: ?x)`, over facts of `holder` at `Wrap[Int64]` and at `Wrap[Colour]`, is refused at
    load. A goal at a type parameter of its own clause does not take its type from the
    `SortDomain` that the citation passed. The user, 2026-12-23: "Agree with way A". It takes back
    the user's decision of 2026-11-27 (060.1 §8.16), which is built and measured the same day
    (`docs/measurements/060.1-review/tag-over-facts-today.txt`): the goal took the facts kept
    under the type that the citation's `SortDomain` names. At point 34 that way was not shown, so
    it was asked here with both. The reason shown: a type that is known only when the program runs
    can be compared only for being the same, so a value of a sort that refines the column's sort
    would get other answers through a rule with a type parameter than at a goal that writes the
    type. One rule for every type is written through a rule with no typed column, with a clause
    for each type, and `narrow` (section 2.4 there). Proposal 060.1 says it in its new §10, row 6.

51. Nothing works with a type when the program runs. The user, 2026-12-23, on the sentence of
    060 §6 "So when the program runs, two types are compared only for being the same": "What
    means "compare two types only for being the same" ?  --  subtyping is ignored ?  Where and why
    its ignored?", "Why we compare types at runtime ?!!", "Only one case,  when we work with types
    in runtime is error handling (TypePatterns)", "But it can be compiled to the form without
    runtime types,  if needed", "Otherwise,  we should not compare types in runtion, we should do
    it at compile-time". The design does not change, and its words do. Subtyping is asked when
    the program is loaded, where the load chooses the clauses for a goal (060 §4), and nowhere
    else (decision 13: "assumed subtyping is resolved during compillation"). What is left when the
    program runs is a lookup: the search finds the clauses of a goal by its term, and the types
    are constants in that term, written at load, as they would be a part of a mangled name. No
    choice is made in it, so it can be compiled further into the name of the relation, if needed.
    The paragraph of 060 §6 is reworded so (the user: "ok"; `docs/design/060.1-review-after-060.md`,
    section 5, point 5). Decision 50's reason is said in these words too: a choice made when the
    program runs needs a type passed from one goal to the next, which item 7 of the rule excludes.
52. `narrow`, `narrowAndFill` and `fillEach` are rules of `SortDomain` (2026-12-31). A program writes
    `SortDomain[A].narrow(?x, ?y, ?open)` and `SortDomain[A].narrowAndFill(?x, ?y)`, in the form of
    `SortDomain[A].check(…)`, and `SortDomain.fillEach(?open)` with no type: each part in `?open` has
    its own `SortDomain`. It changes the spelling of decisions 31 and 43, and nothing else of them.
    Alternatives not taken: the three beside `SortDomain` in `anthill.reflect`, as `narrow[A](…)`,
    where `narrow` states the requirement `SortDomain[A]` again; the same in `anthill.prelude`,
    apart from the sort whose `check` they run. `narrow` is the same for every type: a type's own
    block does not write it.
53. `?rest` and `?open` are a `List[SortDomainTask]` (2026-12-31): `docs/design/077.1-check-and-open.md`.
    So §10 of proposal 060 has no item on the type of `narrow`'s third column.
54. A test that waits on a variable runs before any other goal that waits on it, and to its end
    (2026-12-31): the same file. It is what decision 29 asks: a value is tested at the moment the
    variable gets it.
55. An operation that reads a rule makes a query of it, so the reading has the `fill` goal of a query
    at its end (2026-12-31; 060, "The rule", item 2). Over `rule colour(?c: Colour) :- true`, the
    operation `firstTwo() = colour.takeN(2).length()` answers `2`, as today. Not taken: a reading with
    no `fill` goal; `takeN(2)` would then read one colour with no value, and `firstTwo()` be `1`.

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
`wi_v69ps_s3b3_typechecked_arguments_test`, cut down).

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

Decided 2026-12-31: inside `SortDomain` (decision 52).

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
| 1 | "The rule", §1 "A typed column", §2 "A column with no written type" | 740 | approved 2026-12-21: "yes, approved". Four passages of it were changed by decision 38 (§2.37, point 5, passages 1 to 3 and 14). The user approved the first three as shown, 2026-12-21: "yes"; the fourth is the same correction, found after |
| 2 | §3 "The caller proves what it passes" | 1 240 (1 786 on 2026-12-23) | asked 2026-12-21, and not answered. Asked again 2026-12-22, after decision 38 and the rule for a cut. Asked a third time 2026-12-23, after decisions 39 to 47, and approved: "yes" |
| 3 | §4 "Clauses of one rule at different types", §5 "Facts", §6 "The rule head as a term" | 1 480 (1 779 on 2026-12-23) | asked 2026-12-23, and approved: "ok" |
| 4 | §7 "A requirement at a rule's type parameter", §8 "A value the program writes", §9 "What was weighed", §10 "Not decided" | 1 450 (2 523 on 2026-12-23) | asked 2026-12-23, and approved: "yes" |
| 5 | the six changes to proposal 077, after §10 (thirteen passages with change 14, on 2026-12-23) | 1 080 | asked 2026-12-23, and approved: "yes" |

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

**Reading 2, asked again 2026-12-22: what changed in §3 since it was first asked.**

| where in §3 | what changed | where it is shown, old and new | seen by the user |
|---|---|---|---|
| "A variable that the rule head types is proven in the whole body" | a value from an untyped place is tested before the variable gets it | §2.37, point 5, passage 4 | yes: "yes", 2026-12-21 |
| the new variable and the operation | "An operation has no fill: it gives its argument no value." | passage 5 | yes |
| `narrow`, two sentences | `narrow` tests the value before `?y` gets it | passage 6 | yes |
| `own` and `ownLate` | "each value that `src` gives is tested before `?l` gets it" | passage 7 | yes |
| `opFirst`, `opLast`, `opInRule` | `ownI` tests what `src2` gives; `inc5` is called with `5` alone | passage 8 | yes |
| the last paragraph, first sentence | "A call runs no test in the rule that it calls." | passage 9 | yes |
| a new paragraph after it | a clause that holds a cut: the rule that is called runs its own fill | §2.38 | reported 2026-12-21; read with this reading |

§3 was read once more as a whole after these changes, against the decisions of §2.1. Nothing else
was changed.

**The question of reading 2.** Is the text of §3 approved as it stands?

**Reading 2, asked a third time 2026-12-23, after decisions 39 to 47.** Answered: "yes". §3 has
1 786 words now (a script over the draft, 2026-12-23). The parts were compared with the text of
the last commit (`git show HEAD:docs/design/060-draft.md`), paragraph by paragraph.

| part of §3 | words | where it stands |
|---|---|---|
| paragraphs rewritten since the reading was first asked, each shown as old and new | about 1 320 | approved piece by piece: §2.48, points 18 ("yes"), 19 ("yes"), 20 ("yes"), 21 ("yes") and 23 ("ok") |
| paragraphs and programs not changed since 2026-12-21 | 467 | asked twice with the whole section, and not answered |

*The parts that are not changed, in the order of the section.*

| the part | what it says | the decision it is written from |
|---|---|---|
| "This proposal changes what the typing reads of a rule that a goal calls. …", and "The rest of this section is what this proposal adds to the typing. …" | the typing reads the types that the heads of the rule's clauses write, and nothing else | 37 |
| "**A variable at an untyped column has no proof.** …" | a variable that a goal has at an untyped column has no proof, wherever that goal is written. `narrow` gives its value to a second, typed variable | 28 |
| "A written check, `SortDomain[A].check(?x)`, is a goal that tests a value. It proves nothing to the load: …" | after the check the variable has no type, as before | 35 |
| "A value with no proof is not passed at a typed position. …", the program with `isInts`, `src` and the five rules `viaSrc` to `viaSrcNarrowed`, and the paragraph that explains the four refused ones | a clause that passes a value from an untyped column to a typed rule is refused at load, in either order of the two goals, under a second name, and after a written check | 28 and 35 |
| the programs `own`, `ownLate`, and `inc5`, `src2`, `ownI`, `useInt`, `opFirst`, `opLast`, `opInRule` | the text of the programs. The paragraphs that explain them are rewritten, and approved | 33 |
| "A host operation's result is proven at its declared type, … A debug switch, off by default, …" | a wrong value from a host function is a fault of the host | 21 |
| "A query's values are typed at load, as a clause's are." | one typing for a query and for a clause | |

*One sentence that this reading finds inexact.* §3 to §10 were read again against the rule and
decisions 1 to 48 (2026-12-23; read, and nothing run). §4 to §10 hold. In §3, the paragraph on a
call of an operation that waits:

*Draft now* (word for word):

> If a typed variable has no value when a call of an operation is reached, the call waits. It
> runs when a goal of the body gives the variable a value, or when the `fill` goal at the end of
> the body does.

*New:*

> If a typed variable has no value when a call of an operation is reached, the call waits. The
> call runs when the variable gets a value. A goal that runs later gives it, in the same body or
> in the body of a caller, or the variable's `fill` goal does (item 2 of the rule).

*Why:* the goal that gives the value is not always in the body that has the call, and neither is
the `fill` goal. §3's own example shows it:

```anthill
rule useInt(?n: Int64, ?x) :- ?x <=> inc5(?n)
rule opInRule(?x) :- useInt(?n, ?x), ownI(?n)       -- loads
```

| what | where it is |
|---|---|
| the call `inc5(?n)`, which waits | in the body of `useInt` |
| the goal that gives `?n` its value, `ownI(?n)` | in the body of `opInRule`, the caller |
| the `fill` goal of `?n` | at the end of the body of `opInRule`: `?n` is a typed variable of `useInt`'s rule head, so `useInt` gets none for it (item 2) |

The example that follows the sentence in the draft, `rule codes(?n) :- colour(?c), ?n <=>
code(?c)`, does not change: there the `fill` goal of `?c` is in the body that has the call.

*Line breaks.* Three paragraphs of the draft had a line broken in the middle (under
`viaSrcNarrowed`, under `own` and `ownLate`, and §10 item 5). They are joined again. No word
changed: the script compared the words of the file before and after.

**The question of reading 2, the third time.** Is §3 of the draft approved, with this one sentence
changed? The paragraphs that were approved piece by piece are not asked again. What is asked is
the seven parts of the table above, as they stand in the draft, and the new sentence.

*Answered (2026-12-23):* "yes". The sentence is written into §3 of the draft the same day. §3 is
approved: reading 2 is done.

**Reading 3: §4 to §6, asked 2026-12-23.** Answered: "ok". The three sections have 1 779 words
(a script over the draft, 2026-12-23). The parts were compared with the text of the last commit
(`git show HEAD:docs/design/060-draft.md`), paragraph by paragraph.

| part of §4 to §6 | words | where it stands |
|---|---|---|
| paragraphs rewritten since 2026-12-21, each shown as old and new | 700 | approved piece by piece: §2.37, point 5 ("yes"), and §2.48, points 19 ("yes"), 22 ("Ok"), 24 ("ok") and 34 ("ok") |
| paragraphs and programs not changed since 2026-12-21 | 1 079 | never asked as a text |

*The parts that are not changed, in the order of the sections.*

| the part | what it says | the decision it is written from |
|---|---|---|
| §4, "What this section is for", two paragraphs | a goal gets its answers only from the clauses whose column has the type of its argument. The test in front of each clause's body is gone, so the choice is made when the program is loaded | 7 and 10 |
| §4, "The rule": the three cases | the clause applies; the clause does not apply; it is not known at load, and then the load refuses the rule that has the goal | 10, 17 and 24 |
| §4, "Cases 1 and 2: an example" | `p` at `Int64` and at `String`, and `rule q(?y: String) :- p(5, ?y)`: `q(?y)` answers `"Int"`, and the body of clause 2 does not run | 10 (the user's example) |
| §4, "Case 3, first example: the argument has no type" | `rule which(?v, ?y: String) :- seed(?v), p(?v, ?y)` is refused. `whichC` has a clause for each type, and narrows the value in each | 17 |
| §4, "Case 3, second example: the argument's type is wider than the column's" | `kind` at `Figure` and at `Square`. `viaFig` is refused. `kindP` writes the choice as a pattern in a body. A `Figure` that writes a domain of its own makes a `Square` at `Figure` case 3 | 24 and 26 |
| §5, the first paragraph and its program | a fact with no declared type is untyped: `ints` is refused, `intsC` narrows, `seedInt` writes the type on its own column | 12 and 18 |
| §5, the last paragraph | a fact of an entity has the types that its entity's fields declare | 18 |
| §6, the head as a term, and its table | `anthill.kernel.TypedHead(relation, argument types, arguments)`, for a typed rule, a rule with no typed column, a fact, and a fact of an entity | 13, 15 and 18 |
| §6, a goal as the same term, and its table | a goal's argument types hold what the load knows, and `?` where it knows nothing. A goal reaches a clause if the two terms match. Nothing about a type is kept beside the term | 13 |
| §6, the last two paragraphs | the load writes a goal at the column type of each clause that it has chosen, so two types are compared only for being the same when the program runs. `types(…)` and `args(…)` stand in for names not chosen yet | §2.9: the user, "assumed subtyping is resolved during compillation" |

*One sentence of point 34 is too broad.* It was approved on 2026-12-23 ("ok"), and I found the
fault after it was written into the draft. Read from the text, nothing run.

*Draft now* (word for word; §4, the paragraph on a type parameter, its last sentence):

> A type parameter of the clause that has the goal is case 3 (the third example).

*New:*

> An argument whose type is a type parameter of the clause that has the goal is case 3 at a
> column of another type (the third example).

*Why:* the sentence left out "at a column of another type", and so it speaks against §7's
example, which was approved in point 30:

```anthill
rule dup[E](?l: List[E]) :- ?l <=> [?x, ?x]
rule dupPairs[F](?l: List[Pair[F, Bool]]) :- dup[Pair[F, Bool]](?l)
```

| the goal | the argument's type | the column's type | the case |
|---|---|---|---|
| `dup[Pair[F, Bool]](?l)`, in `dupPairs` | `List[Pair[F, Bool]]`, with `F` a type parameter of `dupPairs` | `List[E]`, and the goal fixes `E` as `Pair[F, Bool]`: the same type | case 1: the clause applies |
| `p(?x, ?y)`, in `viaT` | `T`, a type parameter of `viaT` | `Int64` in clause 1 of `p`, `String` in clause 2: another type | case 3 |

So a type parameter of the goal's own clause does not make case 3 by itself. It does where the
column's type is another type, because the load does not know inside the clause whether the
parameter is that type. The text of the third example is right as it stands: it speaks of `p`.

**The question of reading 3.** Is §4 to §6 of the draft approved, with this one sentence changed?
The paragraphs that were approved piece by piece are not asked again. What is asked is the ten
parts of the table above, as they stand in the draft, and the new sentence.

*Answered (2026-12-23):* "ok". The sentence is written into §4 of the draft the same day. §4 to
§6 are approved: reading 3 is done.

**Reading 4: §7 to §10, asked 2026-12-23.** Answered: "yes". The four sections have 2 523 words
(a script over the draft, 2026-12-23, after the five changes of §2.48, point 35). The parts were
compared with the text of the last commit (`git show HEAD:docs/design/060-draft.md`), paragraph
by paragraph and bullet by bullet.

| part of §7 to §10 | words | where it stands |
|---|---|---|
| paragraphs, bullets and items written or rewritten since 2026-12-21, and answered | about 1 360 | approved piece by piece: §2.37, point 5 ("yes"), and §2.48, points 19 ("yes"), 25 ("ok"), 27 ("ok"), 28 ("ok."), 30 ("yes"), 33 ("ok") and 35 ("yes") |
| §10, items 4, 7, 8 and 9 | about 235 | shown in §2.48, point 26, old and new. The user spoke of two other items, and not of these four |
| paragraphs and bullets not changed since 2026-12-21 | 927 | never asked as a text |

*The parts that are asked, in the order of the sections.*

| the part | what it says | the decision it is written from |
|---|---|---|
| §7, the first two paragraphs | a rule declares a requirement as a goal after `:-`: `requires WeakOrd[A]`. Each citation passes a provider, and the load finds it or refuses the citation. The keyword may be left out. A typed column at a type parameter is such a requirement too: each citation passes the `SortDomain` | the user, 2026-12-20, on the one form `requires X` ("We have set in requires X be optional, if X is type."); proposal 079 |
| §8, the first three paragraphs and the program | a sort with constructors has a derived domain, or writes its own. A written domain says which of the values that the constructors build are values of the sort: `Pair`, and `isPair(?p)` answers six of the nine pairs | 23 |
| §8, "The load runs the check on each value the program writes at a typed position" | the check holds: the value is proven. It fails: a load error. It waits on a variable: the clause narrows the value, as `withRed` does | 23 |
| §8, "An operation body has no goals, so it cannot narrow", and the last paragraph | `operation mk(c: Colour) -> Pair = pair(a: red, b: c)` is refused. A typed rule builds such a value. A written domain should come to mean a constructor with a proof | 25 |
| §9, twelve bullets | each records one decision: the test at the caller; a typed column, and no written check, gives a type; no list of what proves a value; no sign for `narrow`; an untyped rule knows nothing of its columns; clauses are chosen by the goal's type; a value whose type only the run could tell is a load error; a wider sort at a clause of a refining sort is a load error; a fact with no declared type is untyped; the written domain decides; an operation body that builds such a value is a load error; the head's types are in one kernel term | 7, 35, 37, 36, 8, 10, 17, 24, 18, 23, 25 and 13, in that order |
| §10, item 4 | an explicit bridge from untyped code to a typed rule is a later proposal: `untype(p)(?v, ?y)` or `bridge(p, ?v, ?y)` in place of the two clauses of `pAny` | 19 |
| §10, item 7 | a rule that an operation reads, `colour.takeN(2)`: item 2 of the rule does not say where such a reading gets a `fill` goal. Decided 2026-12-31: decision 55 | |
| §10, item 8 | a column at which one clause writes a type and another writes none: whether the load refuses a goal with a new variable there is not decided | |
| §10, item 9 | the type of the third column of `narrow` has no name yet, and its `fill` gives no values | |

*What the second reading of these sections found.* Five small things, corrected in §2.48, point 35,
before this reading was asked. Nothing more.

**The question of reading 4.** Is §7 to §10 of the draft approved as it stands? The parts that
were approved piece by piece are not asked again. What is asked is the nine parts of the table
above.

*Answered (2026-12-23):* "yes". §7 to §10 are approved: reading 4 is done. With readings 1 to 3,
the whole text of the draft, from "The rule" to §10, is approved. What is left is reading 5: the
list of changes to proposal 077.

**Reading 5: the list of changes to proposal 077, asked 2026-12-23.** Answered: "yes". The list
stands after §10 of the draft, "Changes to proposal 077 that go with this text". Nothing of it is
applied to proposal 077.

*What was checked before the reading was asked* (2026-12-23; read, and one script; no Anthill
program run).

- Each passage that the list quotes as "077 now" is in
  `docs/proposals/077-rule-members-and-domain-provisions.md` word for word, once: a script
  compared the twelve quotes with the file, with line breaks left out.
- Each "New" text was read against the draft as it is approved now. Each pointer of a "New" text
  into 060 names a section or a passage that the draft has: "The caller proves what it passes"
  (§3), "A column with no written type" (§2), "A value the program writes" (§8), "The rule" and
  its items 1 and 2, "A cut" (§3), §1, §7, and §10, item 3.
- 077 was searched for "trusted", "in front of", "after the body", "guard" and "walks". One
  passage that states the old design has no note: §9, "A goal at a rigid is a requirement", its
  first consequence. It is change 14, below. The review of 077 (`077-review-after-060.md`,
  finding 6) did not have it.

| change | passage of 077 | where it stands |
|---|---|---|
| 1 | §9, "The rule": a new first bullet, "A type is its check" | the same text as on 2026-12-21. Never asked |
| 2 | §9, the bullet "A written domain's `check` is derived from its `fill`": the goal `all(blue)` | the same text as on 2026-12-21. Never asked |
| 3 | §9, the table "What each use becomes": the row of the guard | rewritten for decision 38, and approved: §2.37, point 5 ("yes") |
| 4 | open question 8, after its decision; the cut (the review's change 11) is in it | approved: §2.48, point 29, piece 1 ("ok") |
| 5 | §9, "What it gives" | the same text as on 2026-12-21. Never asked |
| 6 | §1, the bullet "A sort that defines its own domain writes its provision" | two words changed since 2026-12-21: "lists" is "gives", and "060.2" is "060". Never asked |
| 7 and 8 | §4, the equation; §7, "What stays" | approved: point 29, piece 2 ("yes") |
| 9 and 10 | §8, the row of stage S3b; open question 9, the reason of its decision | approved: point 29, piece 4 ("ok") |
| 12 and 13 | §1, the cases of `fill`; §9, a new bullet "`narrow` runs this `check`" | approved: point 29, piece 3 ("ok") |
| 14 | §9, "A goal at a rigid is a requirement": its first consequence | new, below |

*What changes 1, 2, 5 and 6 say.* Their full texts are in the draft's list.

| change | 077 now | new | the decision |
|---|---|---|---|
| 1 | no such sentence | a bullet: "`v` is a `T`" means that `SortDomain[T].check(v)` holds, at load and when the program runs. The load runs the check on a value that the program writes at a typed position: it holds, and the value is proven; it fails, and the load refuses the program; it waits on a variable, and the program narrows the value | 23 |
| 2 | "`rule all(?x: Colour) :- true` answers `red` and `green`, and `all(blue)` answers nothing." | "… and a goal `all(blue)` is refused at load: the load runs the check on `blue`, and it fails." | 23 |
| 5 | "an inferred concrete column gets `check` and no `fill`, so a value from a query is checked where it enters (row 1's junk list refused)" | the same paragraph, and a note: superseded. A column with no written type has no type, and gets no check. A rule that passes such a column to a typed position is refused at load | 6 and 8 |
| 6 | "A written provision REPLACES the derivation for its carrier; a second provision of `SortDomain` at one carrier is refused at load (§5.1)." | the same sentence, and after it: a written domain may say which of the values that its constructors build belong to the sort (`pair`, with `?a != ?b`). It should come to mean a constructor with a proof (proposal 072). Until then an operation body that builds such a value from a part the load cannot decide is refused | 25 |

*Change 14, new.*

*077 now* (word for word; §9, "A goal at a rigid is a requirement", the first of its two
consequences, with the note that 077 already has):

> - **A value the typer has at `X` needs no check.** An operation parameter `v: X`, a part of one,
>   a typed call's result conforms by type preservation, so its column is TRUSTED —
>   WI-20261124-YFD7F's `__trusted` slot, extended to a citation from an operation body (that
>   ticket's S2 left it out). So `has[X](v)` keeps loading without the requirement, and runs no
>   check. Only a column the call leaves OPEN (generation) or hands a value the typer does not have
>   at `X` (a downcast from a wider type) needs the dictionary.
>   *WITHDRAWN in part (user, 2026-11-27; 060.1 §8.18): trusted always WRAPS the dictionary, as
>   YFD7F delivered it, so `has[X](v)` runs no check but does need `requires SortDomain[T = X]` —
>   the dictionary is also what names `X` to a goal over a parametrized relation (060.1 §8.16).
>   "Needs no check" stands; "keeps loading without the requirement" does not.*

*New:* the same bullet and its note, and after them:

> *SUPERSEDED IN PART (060's rewrite; user, 2026-12-20 to 2026-12-22): no column is trusted or
> not trusted. The caller proves each value that it passes, and the rule that is called runs
> nothing for its columns; a value that nothing proves is refused at load (060 §3). "Needs no
> check" stands, and so does "does need `requires SortDomain[T = X]`": each citation passes the
> `SortDomain` of the type that it fixes (060 §7).*

*Why:* decision 7. It is the same case as change 10, at another passage of 077: the bullet says
that a column "is TRUSTED", by a slot that the rewrite has no use for. What the bullet concludes
stands.

**The question of reading 5.** Is the list of changes to proposal 077 approved, with change 14
added? The changes that were approved piece by piece are not asked again. What is asked is
changes 1, 2, 5 and 6 as they stand in the draft, and change 14.

*Answered (2026-12-23):* "yes". Change 14 is written into the draft's list the same day. The list
is approved: reading 5 is done. All five readings are done: the text of the draft, from "The
rule" to §10, and the thirteen changes to proposal 077 are approved.

**Applied 2026-12-23.** The approved text is written into the two proposals. Nothing is committed.

| file | what was done | how it was checked |
|---|---|---|
| `docs/proposals/060-clause-level-requirements-and-typed-heads.md` | the approved text, from "The rule" to §10, in place of the old text. The file keeps its name, so the links to it stand. Its title is "060: A type in a rule head" | a script compared it with the draft word for word: 7 803 words each, and fourteen places differ, of two kinds: the items of §10 have the numbers 1 to 10 (the draft's 3a is 4), and the seven pointers into this record have their whole path |
| `docs/design/060-before-the-rewrite.md`, new | the text of 060 as it stood before, whole | a script: equal to the committed text, but for one link to proposal 067 |
| `docs/proposals/077-rule-members-and-domain-provisions.md` | the thirteen passages, as the list says. 8 308 words before, 9 373 after | a script compared each new text with the list word for word; the changed lines were read |
| `docs/design/060-draft.md` | a paragraph at its top: applied, kept as approved, and no longer the text | |

*Three things in it are mine, and were not read by the user.*

1. *The head of the new proposal file.* The approved text begins at "The rule". Above it the file
   has this status line, "Relates to" as the draft had it (with "the changes to it that go with
   this text are written there" at 077), and the draft's line on words:

   > Status: Rewritten with the user, 2026-12-20 to 2026-12-23, and approved 2026-12-23. The rules
   > as written here are not built as a whole: the build is WI-20261221-KRBX3. What is built is
   > stated in `kernel-language.md` §5.3, which changes when these rules are built. The text as it
   > stood before the rewrite is kept in `../design/060-before-the-rewrite.md`: a reference
   > "060 §2.3" written before 2026-12-23, in code, in `kernel-language.md` or in another
   > proposal, means a section of that text. Each decision, in the user's words:
   > `../design/060-rewrite.md` §2.1. A chapter to read beside this text, which tells the
   > translation goal by goal: `../design/060-translation.md`.

2. *The old text is kept whole, and no reference to it is changed.* 167 lines in 65 files cite a
   section of the old text by its number (counted by a search, 2026-12-23, after the changes):
   "060 §2.3" 64 times, §2.2 31, §2.1 26, §2 24, §3 13, §4 7, §5 4, §1 3. They are 46 lines of
   the Rust code and 30 of its tests, 43 lines of tickets, 24 of other proposals (067, 077, 068,
   052, 058, 061, 010.1, 060.1), 12 of design files, 6 of `kernel-language.md`, and 6 of the
   examples, the Scala code and the standard library. They describe what is built, and the new
   text has other sections under those numbers, so the status line says how such a reference is
   read. They change when the rules are built. In proposal 077 the two do not meet: its four old references are all "060 §2.3", and
   the new notes cite §1, §3, §7 and §10, with "060's rewrite" or a title beside each.

3. *Not changed:* `docs/kernel-language.md` (it says what is built), proposal 060.1 (not read
   again after the rewrite; its §8.16 and §8.18 are named in changes 10 and 14), and every file
   of code.


### 2.37 Which values a typed column tests (the review of 077, 2026-12-21; decided the same day: only a value that nothing proves, decision 38; applied to the draft the same day)

**What this section is for.** The review of proposal 077
(`docs/design/077-review-after-060.md`, section 5) asked where the test of a typed variable runs.
The user answered "way 2", and asked why the question was there again. This section says why. It
states the rule. It shows each sentence of the draft that changes, old and new. The sentences were
written into the draft 2026-12-21, after the user's "yes" (point 7).

**1. The decision, in the user's words** (2026-12-21). "way 2.  but I think we decise this when
moving check to call-side.  Why this  question is again here?" And: "in proposal 60,  we move call
of check to the situation, when we pass untyped value to clause, that require typed arguments".

**2. Why the question came back.** It was decided, and my text undid a part of it.

- *2026-12-20, decision 7 (§2.4).* The user: "maybe better do this check on call-side (i.e. refuse
  passing untyped variable into typed call), then check will not needed", and "Let move in the
  caller". The design written there: "The callee has no guard and no check in front: only the fill
  after its body".
- *2026-12-21, §2.27.* I found a program in which a wrong value still reached an operation. `rule
  ownI(?n: Int64) :- src2(?n)` takes its value from an untyped rule inside its own body. No clause
  passes an untyped value to a typed call there, so the refusal of decision 7 does not see it.
- *The fix I recommended.* Of three ways, the first: "the test of a typed column begins to wait in
  front of the body, as it does today". The user said "yes" to the corrected §1, and that is
  decision 29. The reason the user gave was "the goal of type analysis is prevent leakage".
- *What that fix does besides.* A check that waits in front of a body tests every value that its
  variable gets, also a value that typed code gives. The draft's own table says so: "`fromBody(?x)`
  … the body gives `?x` the value `red`, and it is tested then". So a check stood in front of the
  body of the rule that is called, against decision 7. I did not see that then.
- *The narrow fix was there.* It was the third way of §2.27: "the value reaches the caller's
  variable only after the test". I recommended against it, because the first way "is what is
  built, and it is measured".
- *The review* measured what the first way costs (its finding 2), and I asked "way 1 or way 2".
  It was no new question. It was a correction of my wording of decision 29, and I should have
  shown it as one.

**3. The rule.**

> A typed variable takes a value that nothing proves only through a test. Such a value comes from
> an untyped column of a goal of the body, or from `<=>` with a value that has no proof. It is
> tested with the check of the type before the variable gets it. A proven value is not tested.
> Nothing is tested in front of a body.

In the user's words it is one situation: an untyped value comes to a typed variable. It has three
forms in a program:

| where an untyped value comes to a typed variable | what the program writes | where the check runs |
|---|---|---|
| a clause passes it to a typed column of a rule, or to an operation | refused at load. The program writes `narrow[A](?x, ?y)` (decisions 6, 28 and 35) | in `narrow`, at its `?y <=> ?x` |
| a goal of the body has a variable that the rule head types at an untyped column (decision 30) | nothing more: `rule ownT(?r: List[Int64]) :- src3(?r)` | at that goal: the value that `src3` gives is tested before `?r` gets it |
| `<=>` joins a variable that the rule head types with a value that has no proof | nothing more: the body of `narrow`; `rule mkPair(?c: Colour, ?p: Pair) :- ?p <=> pair(a: red, b: ?c)` | at that `<=>` |

What stays of decision 29 is what it is for: no goal is given a value of another type. What
changes is how. The value is tested before the typed variable gets it, where it was tested at the
moment the variable got it. And only a value that nothing proves is tested, where every value was.

**4. The two directions at such a place** (read from the rule; not built).

- *From typed to untyped.* A value that the typed variable has goes to the untyped place as it
  is. It is proven, and an untyped place takes any value. So `seedInt(77)`, over `rule seedInt(?n:
  Int64) :- seed(?n)`, looks `77` up, as it does today (11 steps, measured: the review, 3.4).
- *From untyped to typed.* A value that comes from the untyped place is tested, and then the typed
  variable gets it.
- *No value yet.* If the untyped place has no value yet, or its value has a part with no value,
  that value or that part is tested when it is there, and the typed variable gets it then. Until
  then the typed variable does not have it. So a goal that waits for the typed variable is never
  given an untested value, in whatever order waiting goals run.

The last line closes the point that section 5 of the review called not worked out. It needs no
rule about the order of waiting goals. How it is built is a matter of ticket WI-20261221-KRBX3.

**5. Each passage of the draft, old and new.** `docs/design/060-draft.md`. Applied 2026-12-21.

*(1) "The rule", item 1* (approved in reading 1).

- *Draft now:* "**The type tests and lists.** A value that `?x` gets is tested at the moment it
  gets it. If `?x` has no value when the body ends, the column's fill gives it each value of `T`,
  one answer per value."
- *New:* "**The type tests and lists.** A value that nothing proves is tested before `?x` gets
  it, and `?x` gets it only if the test holds. Such a value comes from an untyped column, or from
  `<=>` with a value that has no proof (§3). A proven value is not tested. If `?x` has no value
  when the body ends, the column's fill gives it each value of `T`, one answer per value."
- *Why:* the old sentence tests a value that typed code gives too.

*(2) §1, the paragraph under the example* (approved in reading 1).

- *Draft now:* "A typed column `?x: T` does two things when a goal of the rule runs. It tests: a
  value that `?x` gets is tested with the check of `T` at the moment `?x` gets it. It lists: if
  `?x` has no value when the body ends, the fill of `T` gives it each value of `T`."
- *New:* "A typed column `?x: T` does two things when a goal of the rule runs. It tests: a value
  that nothing proves is tested with the check of `T` before `?x` gets it. A goal of the body
  gives such a value at an untyped column, and so does `<=>` with a value that has no proof (§3).
  A proven value is not tested. It lists: if `?x` has no value when the body ends, the fill of `T`
  gives it each value of `T`."

*(3) §1, two lines of the table, and a sentence after it* (approved in reading 1).

| goal | draft now, "what the typed column does" | new |
|---|---|---|
| `fromBody(?x)` | "the body gives `?x` the value `red`, and it is tested then" | "nothing: the body writes `red`, and the load has proven that it is a `Colour`" |
| `twoColours([red, ?c])` | "`red` is tested, and the fill lists `?c`" | "the load has proven `red`, and the fill lists `?c`" |

- *New, after the table:* "None of the three goals tests a value: no value in them is without a
  proof. `own` in §3 is a rule that tests."

*(4) §3, "A variable that the rule head types is proven in the whole body".*

- *Draft now:* "A goal of the body may have such a variable at an untyped column, and `<=>` may
  join it with a variable that has no proof. Every value the variable gets is tested at the moment
  it gets it (§1), so no goal after it is given a value of another type."
- *New:* "A goal of the body may have such a variable at an untyped column, and `<=>` may join it
  with a value that has no proof. A value that the variable has goes there as it is. A value that
  comes from there is tested before the variable gets it (§1). If that value, or a part of it, is
  not there yet, it is tested when it is there, and the variable gets it then. So no goal is given
  a value of another type."

*(5) §3, the new variable and the operation.*

- *Draft now:* "An operation has no fill, and no test in front of its body."
- *New:* "An operation has no fill: it gives its argument no value."
- *Why:* a rule has no test in front of its body either.

*(6) §3, `narrow`: two sentences.*

- *Draft now:* "The body gives `?y` the value of `?x`, and the value is tested at that moment
  (§1)."
- *New:* "The body gives `?y` the value of `?x`. `?x` has no proof, so the value is tested before
  `?y` gets it (§1)."
- *Draft now:* "`viaSrcNarrowed` passes the value through `narrow`. `?ints` gets it at a typed
  column, where it is tested: every element of the list is looked at, and `"junk"` fails."
- *New:* "`viaSrcNarrowed` passes the value through `narrow`, and `narrow` tests it: every element
  of the list is looked at, and `"junk"` fails."

*(7) §3, `own` and `ownLate`.*

- *Draft now:* "The rule head types `?l`, so each value is tested at the moment `src` gives it."
- *New:* "The rule head types `?l`, so each value that `src` gives is tested before `?l` gets it."

*(8) §3, `opFirst`, `opLast` and `opInRule`.*

- *Draft now:* "In `opFirst`, `?n` is new at the call `inc5(?n)`: no goal before the call gives it
  a value, and nothing would test a value before the call gets it. In `opLast`, `ownI` gives `?n`
  at a typed column before the call. In `opInRule`, the call is inside the typed rule `useInt`.
  There `?n` is new at a typed column of a rule, and that column tests each value before the call
  gets it."
- *New:* "In `opFirst`, `?n` is new at the call `inc5(?n)`: no goal before the call gives it a
  value, so the call could only wait. In `opLast`, `ownI` gives `?n` at a typed column before the
  call. In `opInRule`, the call is inside the typed rule `useInt`, and `?n` is new at a typed
  column of a rule. In both, `ownI` tests each value that `src2` gives before `?n` gets it, so
  `inc5` is called with `5` alone."

*(9) §3, the last paragraph, its first sentence.*

- *Draft now:* "A call that passes a proven value runs no test in the callee."
- *New:* "A call runs no test in the rule that it calls. The caller has proven each value that it
  passes, and a new variable has no value."

*(10) §5, `seedInt`.*

- *Draft now:* "`seedInt` writes the type on its own column, and each value is tested at the
  moment `seed` gives it."
- *New:* "`seedInt` writes the type on its own column, and each value that `seed` gives is tested
  before `?v` gets it."

*(11) §8, `mkPair`.*

- *Draft now:* "The value is tested at the moment the body gives it to `?p`."
- *New:* "The load cannot prove the value, so it is tested before `?p` gets it."

*(12) §9, "What was weighed": two lines change, and one is new.*

- *Draft now:* "**When a typed column tests a value: after the body, or at the moment its variable
  gets the value.** Decided: at that moment (§1). After the body, a goal that waits for the
  variable would be given the value before the test."
- *New:* "**When a value that nothing proves is tested: after the body, or before the typed
  variable gets it.** Decided: before (§1). After the body, a goal that waits for the variable
  would be given the value before the test."
- *New line:* "**Which values a typed column tests: every value that its variable gets, or only a
  value that nothing proves.** Decided: only that (§1). A test of every value walks again what
  typed code has built, and it stands in front of the body of the rule that is called."
- *Draft now:* "Decided: proven (§3). Its value is tested at the moment it gets it, so a refusal
  would protect nothing."
- *New:* "Decided: proven (§3). A value from that goal is tested before the variable gets it, so a
  refusal would protect nothing."

*(13) The changes to proposal 077 that go with the draft: changes 3 and 4.*

- *Change 3, draft now:* "for a value, nothing in the callee: … For a variable that has no value,
  the `check` waits in front of the body, and runs at the moment the variable gets a value (060,
  "A typed column"; user, 2026-12-21)."
- *Change 3, new:* "nothing in the callee: … The `check` runs where a typed variable takes a value
  that nothing proves, before the variable gets it: at an untyped column of a goal of the body, or
  at `<=>` with a value that has no proof (060, "A typed column"; user, 2026-12-21)."
- *Change 4, draft now:* "A call that passes a variable with no value sets the `check` to wait in
  front of the body, so that a value the variable gets is tested at that moment, and runs the
  `fill` after the body (user, 2026-12-21)."
- *Change 4, new:* "A call that passes a new variable runs no `check`. It runs the `fill` after the
  body, if the variable has no value then. The `check` runs where a typed variable takes a value
  that nothing proves, before the variable gets it (user, 2026-12-21)."
- *Their "Why" lines* name decision 38 where they name decision 29.

*(14) §1, a fill that lists nothing.* Found when the draft was searched for the old wording,
after the thirteen were applied. It was not in the list that the user saw, and it is the same
correction. Applied, and shown to the user in the report of the same turn.

- *Draft was:* "It leaves the variable with no value, and a value that the variable gets later
  is tested at that moment."
- *Now:* "It leaves the variable with no value. A value that the variable gets later is proven,
  or is tested before the variable gets it, as any value is."

*Also changed, and no text of the proposal:* the status line of the draft's header said "Built
today: §1". It says now "Built today: the listing of §1 … Not built: which values §1 tests".
The sizes in the header are counted again: about 5 100 words, and 1 800, 1 680 and 1 910 for the
three files.

Not changed: item 5 of "The rule" ("a value is walked only where the program writes it: a type on
a head column, or a written check"). It holds as it stands.

**6. What decision 38 does to other decisions.**

- *Decision 7:* kept, and whole again: nothing stands in front of a body.
- *Decision 29:* what it is for is kept. Its wording is replaced (point 3).
- *Decision 30:* kept. In its reason "at the moment it gets it" becomes "before the variable gets
  it".
- *Decision 33* (a new variable is not passed to an operation): kept as decided. One of its two
  reasons is gone. Under this rule `opFirst` would give `inc5` no wrong value: `ownI` tests what
  `src2` gives before `?n` gets it. The other reason stays: no goal before the call gives `?n` a
  value, so the call can only wait, and `rule opOnly(?x) :- ?x <=> inc5(?n)` would wait without
  end. The line of §9 on it is left as it is. Whether the refusal is still wanted is not asked
  here.
- *Reading 1 of the approval (§2.36):* passages 1 to 3 change text that the user approved. They
  were shown with the question of point 7, and the user said "yes". Passage 14 is in reading 1
  too.
- *Not built.* Every "tested before the variable gets it" above is read from the rule.

**7. The question.** Shall the sentences of point 5 be written into the draft as shown?

**Applied 2026-12-21.** The user: "yes". The thirteen passages are in the draft, and passage 14
with them. The draft was then searched for "at the moment", "at that moment", "tested then" and
"in front of the body": no sentence of the old wording is left.


### 2.38 A clause that holds a cut: 077's rule carried into the draft (a correction, 2026-12-21; no question)

**What this section is for.** The review of proposal 077 found that the draft had left out a rule
that proposal 077 already has (`docs/design/077-review-after-060.md`, finding 3). The rule is the
user's decision of 2026-12-10. So it is carried into the draft as a correction, and nothing is
asked.

**The rule in 077** (open question 8): "**AMENDED (user, 2026-12-10): not a clause holding a cut.**
No call in such a clause is trusted, a call whose value the clause has established included. …
Trust would move the callee's `fill` past the cut".

**What the draft said.** Its §3: "`colour` is passed one of `outer`'s own typed columns, and runs
no fill." It named no exception.

**The program** (`docs/measurements/077-review/cut.anthill`; the whole file is in the review, 3.3):

```anthill
rule pair(?l: List[Bool]) :- ?l <=> [?, ?]
rule firstPair(?l: List[Bool]) :- pair(?l), !
```

Measured today: `firstPair(?l)` answers `[true, true]`, one answer. Read by the letter of the
draft, `pair` would run no fill. The cut would come while both cells of the list have no value,
`firstPair`'s own fill would list them afterwards, and `firstPair(?l)` would answer four lists.

**Written into the draft**, 2026-12-21.

- *§3, a new paragraph after the one on `outer`:* "A clause that holds a cut is the exception.
  There a rule that a goal calls runs its own fill, so that the cut comes after the values are
  listed. Over `rule pair(?l: List[Bool]) :- ?l <=> [?, ?]` and `rule firstPair(?l: List[Bool]) :-
  pair(?l), !`, the goal `firstPair(?l)` answers one list, `[true, true]`."
- *The draft's change 4 to proposal 077, one sentence more:* "The amendment of 2026-12-10 stays for
  the `fill`: in a clause holding a cut the callee runs its `fill`. It runs no `check` there: the
  value is proven."

§3 is in reading 2 of the approval, and the changes to 077 are in reading 5. Both are still open,
so the user reads these sentences there. That the new rules answer one list is read from them,
and not run.

**The user, 2026-12-22:** "I can't understood - what exception ?" and "exception for what rule?"

*The answer.* It is an exception to the rule that says which rule lists the values of a variable.
The draft did not state that rule. It only showed it in an example, in the paragraph before. So
the paragraph on a cut named an exception to a rule that the reader had not been given.

*The rule.* A variable may have no value when the body of a rule ends. Then a fill lists its
values. Two rules could run that fill: the rule that is called, or its caller.

- A new variable of the caller: the rule that is called lists.
- One of the caller's own typed columns, or a part of one: the caller lists, after its own body.
  The rule that is called runs no fill. So the values are listed once, and not twice.

*The whole program* (`docs/measurements/077-review/cut.anthill`):

```anthill
namespace m
  import anthill.prelude.{List, Bool}

  rule pair(?l: List[Bool]) :- ?l <=> [?, ?]
  rule firstPair(?l: List[Bool]) :- pair(?l), !
  rule allPairs(?l: List[Bool]) :- pair(?l)
end
```

`pair`'s body gives `?l` a list of two cells, and neither cell has a value. A fill of `List[Bool]`
then lists the four lists.

| goal | answers today (measured, `cut-today.txt`) |
|---|---|
| `m.pair(?l)` | `[true, true]`, `[false, true]`, `[true, false]`, `[false, false]` |
| `allPairs(?l)` | the same four lists |
| `firstPair(?l)` | `[true, true]` alone |

*`allPairs`: the rule, where there is no cut.* `?l` is `allPairs`'s own typed column. So `pair`
runs no fill, and `allPairs`'s fill lists the four lists after its body. If `pair` listed them,
the answers would be the same four. With no cut it does not matter which of the two rules lists.

*`firstPair`: with a cut it matters.*

| which rule lists | what happens | `firstPair(?l)` answers |
|---|---|---|
| `pair`, the rule that is called: the exception | `pair(?l)` gives `[true, true]` first. The cut keeps the first answer | one list |
| `firstPair`, the caller: the rule, with no exception | `pair(?l)` gives one answer, the list of two cells with no value. The cut keeps it. Then `firstPair`'s fill lists the cells | four lists: the cut has cut nothing |

The first line is what is built, and it is measured. The second is what proposal 077 says of it
("trusted it would answer all four lists"). I did not run it.

*A clearer text for the two paragraphs of §3.* Shown to the user 2026-12-22. Not applied.

- *Draft now:* "A call runs no test in the rule that it calls. The caller has proven each value
  that it passes, and a new variable has no value. Over `rule outer(?x: Colour) :- colour(?x)`,
  the goal `outer(?x)` answers the three colours. `outer`'s fill lists them once: `colour` is
  passed one of `outer`'s own typed columns, and runs no fill.

  A clause that holds a cut is the exception. There a rule that a goal calls runs its own fill, so
  that the cut comes after the values are listed. Over `rule pair(?l: List[Bool]) :- ?l <=> [?,
  ?]` and `rule firstPair(?l: List[Bool]) :- pair(?l), !`, the goal `firstPair(?l)` answers one
  list, `[true, true]`."
- *New:*

> A call runs no test in the rule that it calls. The caller has proven each value that it passes,
> and a new variable has no value.
>
> **Which rule lists.** A variable may have no value when the body of the rule that is called
> ends. Then one fill lists its values. For a new variable it is the fill of the rule that is
> called: `colour`'s, in `hasColour` above. For one of the caller's own typed columns, or a part
> of one, it is the caller's fill, after the caller's body. The rule that is called runs no fill
> then, so the values are listed once. Over `rule outer(?x: Colour) :- colour(?x)`, the goal
> `outer(?x)` answers the three colours: `colour` runs no fill, and `outer`'s fill lists them.
>
> **In a clause that holds a cut, the rule that is called always lists.** It runs its own fill,
> also for one of the caller's own typed columns. A cut keeps the first answer of the goals before
> it. So the values have to be listed before the cut.
>
> ```anthill
> rule pair(?l: List[Bool]) :- ?l <=> [?, ?]
> rule firstPair(?l: List[Bool]) :- pair(?l), !
> ```
>
> `pair`'s body gives `?l` a list of two cells with no value. `pair`'s fill lists the four lists,
> and the cut keeps the first: `firstPair(?l)` answers `[true, true]`. If `firstPair`'s fill
> listed them, after the cut, the cut would keep the one list of two cells with no value, and
> `firstPair(?l)` would answer all four lists.

- *Why:* the old text gave the rule only as an example, and then named an exception to it. The new
  text states the rule, then the case of a cut as a rule of its own, each with its example. "Or a
  part of one" is new in the text. It is what is built today (kernel-language §5.3, "a part of
  one destructured by a `<=>`"), and what keeps a typed rule that copies a list at one step for
  each element (the review of 077, 3.1).

**The question.** Shall the new text be written into §3 of the draft as shown?

**The user, 2026-12-22, after that:** "So, rule with cut don't ned feel, because after cut ....
no,  csn't understaand"

*A smaller program* (`docs/measurements/077-review/cut-bool.anthill`): one `Bool` in place of a
list.

```anthill
namespace m
  import anthill.prelude.{Bool}

  rule anyBool(?b: Bool) :- true                  -- its body gives ?b no value; a fill lists true and false
  rule allBool(?b: Bool) :- anyBool(?b)           -- no cut
  rule firstBool(?b: Bool) :- anyBool(?b), !      -- the cut after the call
  rule cutThenBool(?b: Bool) :- !, anyBool(?b)    -- the cut before the call: the values are listed after it
end
```

| goal | answers today (measured, `cut-bool-today.txt`) |
|---|---|
| `anyBool(?b)` | `true`, `false` |
| `allBool(?b)` | `true`, `false` |
| `firstBool(?b)` | `true` |
| `cutThenBool(?b)` | `true`, `false` |

*What a cut does.* `!` keeps the first answer of the goals written before it, and drops their
other answers. It can drop only answers that are there when it runs.

*`firstBool`: the values are listed before the cut.*

1. `anyBool(?b)` runs. Its own fill lists. Its first answer is `?b = true`.
2. `!` runs. It keeps `?b = true`, and drops `?b = false`.
3. The body has ended. `?b` has a value, so `firstBool`'s own fill has nothing to list.
4. One answer: `true`.

*`cutThenBool`: the values are listed after the cut.*

1. `!` runs first. No goal is before it, so nothing is dropped.
2. `anyBool(?b)` lists `true`, then `false`.
3. Two answers. The cut dropped nothing.

*What the rule for a cut prevents.* `?b` is `firstBool`'s own typed column. By the rule "the caller
lists", `anyBool` would run no fill, and `firstBool`'s fill would list after the body, and so
after the cut (read; not run):

1. `anyBool(?b)` runs, and lists nothing. Its one answer leaves `?b` with no value.
2. `!` runs. There is one answer. It keeps it, and nothing is dropped.
3. The body has ended. `firstBool`'s fill lists `true`, then `false`.
4. Two answers, as in `cutThenBool`. The cut would do nothing, though the program writes it after
   the call.

So in a clause that holds a cut, the rule that is called lists. Then the values are there when the
cut runs. The clause's own fill is still there. It has nothing to list, because the variable has a
value when the body ends.

*The paragraph on a cut, second version: the smaller example.* Shown to the user 2026-12-22. Not
applied. The paragraph "Which rule lists" above stays as in the first version.

> **In a clause that holds a cut, the rule that is called always lists.** A cut keeps the first
> answer of the goals before it, and drops their other answers. It can drop only answers that are
> listed before it. So in such a clause the rule that is called runs its own fill, also for one of
> the caller's own typed columns.
>
> ```anthill
> rule anyBool(?b: Bool) :- true
> rule firstBool(?b: Bool) :- anyBool(?b), !
> ```
>
> `anyBool`'s fill lists `true` and `false`, and the cut keeps the first: `firstBool(?b)` answers
> `true`. If `firstBool`'s own fill listed them, it would run after the cut, and `firstBool(?b)`
> would answer both.

**The question, with the second version.** Shall §3 of the draft get the paragraph "Which rule
lists" and this paragraph on a cut?

**The user, 2026-12-22, then:** "Sorry,  where is the rule?"

*Where the rule is written.*

| where | what is there |
|---|---|
| `docs/kernel-language.md` §5.3, line 3530 | the rule, as it is built today |
| the same section, line 3595 | the case of a cut |
| `docs/proposals/077-rule-members-and-domain-provisions.md`, open question 8, lines 536 and 563 | the user's decision of 2026-11-27, and the user's amendment of 2026-12-10 for a cut |
| the draft of 060, §3, lines 237 to 240 | no rule. One example of it, `outer`. That is the fault of the draft |

The spec, line 3530: "**A typed column is checked where its value enters the typed program, not
again inside it** (WI-20261124-YFD7F). A goal of a rule body hands each typed column of its callee
that has a domain either the column's dictionary — the callee checks and fills its argument as
above — or that dictionary with the caller's evidence that the argument conforms, and the callee
then runs neither the column's tests nor its fill. The caller has that evidence for an argument it
has ESTABLISHED at the column's type: one of its own typed columns that has a fill; a part of one
destructured by a `<=>` on the way to the goal …"

The spec, line 3595: "Every goal of a clause that holds a cut is handed the plain dictionary. The
cut would commit past the cells a trusted callee's fill no longer fills before it."

In the spec's words the "dictionary" of a column is the provider of its type, and the "callee" is
the rule that is called. A goal that hands "the caller's evidence" is what this record calls a
trusted call.

*The rule in plain words.*

1. A clause lists the variables of its own typed columns, after its body.
2. A goal may pass one of them, or a part of one, at a typed column of the rule that it calls.
   Then that rule runs no fill there. The caller's fill lists the value, after the caller's body.
3. In a clause that holds a cut, the rule that is called runs its fill all the same.

Point 2 is the rule, and point 3 is the exception to it. The draft says point 1 ("The rule", item
1, and §1). It says point 2 nowhere: it has only the example `outer`.

*Why point 2.* (Measured later the same day, below: `both` and `existsOne`.) The caller's body may still give the variable a value. The listing waits for that.
Over `rule one(?x: Colour) :- colour(?x), ?x <=> green`, `colour` lists nothing. The body gives
`?x` the value `green`, and `one`'s fill then has nothing to list. If `colour` listed, it would
make three values, and `<=> green` would refuse two of them (read from the rules; not run).

*Does a clause with a cut need no fill?* (The user's message before: "So, rule with cut don't ned
feel, because after cut ....".) It has its fill, as every clause has. What counts is when the
values are listed. A fill runs after the body, and so after the cut. A cut drops nothing of what
is listed after it. One more clause in `cut-bool.anthill` shows it:

```anthill
rule cutOnly(?b: Bool) :- !    -- the body gives ?b no value: the clause's own fill lists, after the cut
```

| goal | body | answers today (measured) | which fill lists, and when |
|---|---|---|---|
| `firstBool(?b)` | `anyBool(?b), !` | `true` | `anyBool`'s, before the cut: the cut keeps the first value |
| `cutThenBool(?b)` | `!, anyBool(?b)` | `true`, `false` | `anyBool`'s, after the cut: nothing is dropped |
| `cutOnly(?b)` | `!` | `true`, `false` | the clause's own, after the cut: nothing is dropped |

So a cut cuts the values of a variable only if they are listed before it. In the body of
`firstBool` the one fill that can list before the cut is `anyBool`'s. That is why, in a clause
that holds a cut, the rule that is called runs its fill.

*The text now proposed for §3.* It replaces the two versions above. Shown to the user 2026-12-22.
Not applied.

- *Draft now* (lines 237 to 245): "A call runs no test in the rule that it calls. The caller has
  proven each value that it passes, and a new variable has no value. Over `rule outer(?x: Colour)
  :- colour(?x)`, the goal `outer(?x)` answers the three colours. `outer`'s fill lists them once:
  `colour` is passed one of `outer`'s own typed columns, and runs no fill.

  A clause that holds a cut is the exception. There a rule that a goal calls runs its own fill, so
  that the cut comes after the values are listed. Over `rule pair(?l: List[Bool]) :- ?l <=> [?,
  ?]` and `rule firstPair(?l: List[Bool]) :- pair(?l), !`, the goal `firstPair(?l)` answers one
  list, `[true, true]`."
- *New:*

> A call runs no test in the rule that it calls. The caller has proven each value that it passes,
> and a new variable has no value.
>
> **Which fill lists a value.** A clause lists the variables of its own typed columns, after its
> body (§1). A goal may pass one of them, or a part of one, at a typed column of the rule that it
> calls. Then that rule runs no fill there: the caller's fill lists the value, after the caller's
> body. At any other argument, the rule that is called runs its fill, as `colour` does in
> `hasColour` above. This is the rule that is built today (kernel-language §5.3). Over `rule
> outer(?x: Colour) :- colour(?x)`, the goal `outer(?x)` answers the three colours: `colour` runs
> no fill, and `outer`'s fill lists them.
>
> **In a clause that holds a cut, the rule that is called runs its fill all the same.** A cut
> keeps the first answer of the goals before it. The clause's own fill runs after the body, and so
> after the cut: the cut drops nothing of what that fill lists. So the values are listed before
> the cut, by the rule that is called.
>
> ```anthill
> rule anyBool(?b: Bool) :- true
> rule firstBool(?b: Bool) :- anyBool(?b), !
> rule cutOnly(?b: Bool) :- !
> ```
>
> `firstBool(?b)` answers `true`: `anyBool`'s fill lists `true` and `false`, and the cut keeps the
> first. `cutOnly(?b)` answers both: its own fill lists them, after the cut.

- *Why:* the old text named an exception to a rule that it did not state. The new text states the
  rule, says that it is today's rule and where the spec has it, and then states the case of a cut
  with an example that is measured. The rule is not new, so the draft says it in four sentences
  and points to the spec.
- *One more sentence follows from it.* The draft's change 4 to proposal 077 says "A call that
  passes a proven value runs nothing, as a trusted call does. A call that passes a new variable
  runs no `check`. It runs the `fill` after the body, if the variable has no value then." It says
  the same thing with other words. It is brought in line with the text above, and shown as old and
  new, in reading 5, where the changes to 077 are read.

**The question now.** Shall the new text be written into §3 of the draft as shown?

**The user, 2026-12-22, on two sentences of that text.**

*First:* "A call runs no test in the rule that it calls.  --  What call ?   Is is written in the
previosus sentence?"

No, it is not written in the sentence before. The sentence means any goal of a rule body that
names a rule, at the moment it runs: the goal `colour(?x)` in the body of `rule outer(?x: Colour)
:- colour(?x)`. `docs/terms.md` ("Calls") has the word: "Call. A goal when it runs."

Why the reader cannot tell: in §3 the paragraph before this sentence speaks of a host operation,
and the last "call" before that is the call of the operation `inc5(?n)`. The sentence begins a new
subject, a goal that names a rule, and does not say so. This sentence is passage 9 of §2.37, point
5, which the user answered "yes" to on 2026-12-21. The rule in it stays. Its words change.

- *Was:* "A call runs no test in the rule that it calls. The caller has proven each value that it
  passes, and a new variable has no value."
- *New:* "**A rule tests nothing that it is passed at a typed column.** When a goal in the body of
  a clause runs, it passes its arguments to the rule that it names. That rule runs no test on an
  argument at a typed column. The clause that has the goal is the caller. It has proven each value
  that it passes there, and a new variable has no value."
- *Why "at a typed column":* at an untyped column a rule may test what it is passed. `narrow`
  does: it tests the value of its first, untyped column before its second variable gets it.

*Second:* "A goal may pass one of them, or a part of one, at a typed column of the rule that it
calls.  -- what is the sence of this sentence ?"

Alone the sentence says nothing. It only names a case, and what happens in that case is in the
sentence after it. It is written with "may", as if it allowed something. It is one half of an
if/then, cut in two. What it names, on a program:

```anthill
rule colour(?x: Colour) :- true
rule outer(?x: Colour) :- colour(?x)
rule hasColour() :- colour(?c)
```

| the goal | what it passes to `colour` | which fill lists the colours |
|---|---|---|
| `colour(?x)` in the body of `outer` | `?x`, a variable that `outer`'s own rule head types | `outer`'s, after `outer`'s body. `colour` runs no fill |
| `colour(?c)` in the body of `hasColour` | `?c`, a new variable: it is not in `hasColour`'s rule head | `colour`'s |

"One of them" was the variable of the first line: one that the caller's own rule head types. "A
part of one" is an element of its list or a field of its entity. The spec's example: after `?l <=>
cons(head: ?, tail: ?t)`, `?t` is a part of `?l`.

- *Was:* "A clause lists the variables of its own typed columns, after its body (§1). A goal may
  pass one of them, or a part of one, at a typed column of the rule that it calls. Then that rule
  runs no fill there: the caller's fill lists the value, after the caller's body."
- *New:* "A clause's fill runs after its body. For each variable that the rule head types, and
  that has no value then, it lists the values (§1). If a goal of the body passes such a variable
  to a typed column of the rule that it names, that rule runs no fill at that column. The caller's
  fill lists the values, after the caller's body. The same holds for a part of such a variable: an
  element of its list, or a field of its entity."

*Third:* "Then that rule runs no fill there: the caller's fill lists the value, after the caller's
body.  =--  I can't understand.   Why 'Then',  where is a condition for then ?"

The condition is the sentence before it: the sentence of the second question. The two are one
if/then sentence, cut in two. The first half was written with "may" where "if" was meant, so it
did not read as a condition, and the "Then" of the second half had no condition that a reader
could see. In the new text above they are one sentence: "If a goal of the body passes such a
variable to a typed column of the rule that it names, that rule runs no fill at that column."
In the table above the condition holds for the goal `colour(?x)` in `outer`, and it does not hold
for the goal `colour(?c)` in `hasColour`.

*One more place had the same kind of fault,* a word that points at something the sentence does not
name: "the rule that is called runs its fill all the same". It is now "the rule that is called
always lists. It runs its fill also for a variable that the caller's rule head types."

*The whole text now proposed for §3, in place of lines 237 to 245 of the draft.* It replaces the
text above. Shown to the user 2026-12-22. Not applied.

> **A rule tests nothing that it is passed at a typed column.** When a goal in the body of a
> clause runs, it passes its arguments to the rule that it names. That rule runs no test on an
> argument at a typed column. The clause that has the goal is the caller. It has proven each value
> that it passes there, and a new variable has no value.
>
> **Which fill lists a value.** A clause's fill runs after its body. For each variable that the
> rule head types, and that has no value then, it lists the values (§1). If a goal of the body
> passes such a variable to a typed column of the rule that it names, that rule runs no fill at
> that column. The caller's fill lists the values, after the caller's body. The same holds for a
> part of such a variable: an element of its list, or a field of its entity. For any other
> variable that has no value, the rule that is called runs its fill. kernel-language §5.3 has this
> rule today, with all its cases.
>
> ```anthill
> rule outer(?x: Colour) :- colour(?x)
> rule hasColour() :- colour(?c)
> ```
>
> In `outer`, the rule head types `?x`, and the goal `colour(?x)` passes it to `colour`. So
> `colour` runs no fill, and `outer`'s fill lists the three colours. In `hasColour`, `?c` is not in
> the rule head: it is a new variable. So `colour`'s fill lists the colours.
>
> **In a clause that holds a cut, the rule that is called always lists.** It runs its fill also
> for a variable that the caller's rule head types. A cut keeps the first answer of the goals
> before it. The caller's own fill runs after the body, and so after the cut. The cut drops
> nothing of what that fill lists. So the values are listed before the cut, by the rule that is
> called.
>
> ```anthill
> rule anyBool(?b: Bool) :- true
> rule firstBool(?b: Bool) :- anyBool(?b), !
> rule cutOnly(?b: Bool) :- !
> ```
>
> `firstBool(?b)` answers `true`: `anyBool`'s fill lists `true` and `false`, and the cut keeps the
> first. `cutOnly(?b)` answers both: its own fill lists them, after the cut.

**The question, with this text.** Shall it be written into §3 of the draft, in place of lines 237
to 245?

**The user, 2026-12-22, on that text:** "What mean - passes a variable, that the caller's rule head
types to typed column ?    In what document this is written ?   Why ?!!   -"

*What the phrase means.*

```anthill
rule colour(?x: Colour) :- true
rule outer(?x: Colour) :- colour(?x)
```

`outer`'s rule head is `outer(?x: Colour)`. It writes the type `Colour` on `?x`. The one goal of
`outer`'s body, `colour(?x)`, gives that same `?x` to the rule `colour`. That is all the phrase
says: a goal passes on a variable that has a written type in the rule head of its own clause. In
the phrase "types" is a verb: "the rule head types `?x`" stands for "the rule head writes a type on
`?x`". In a long sentence it reads as a noun, and the sentence falls apart.

What the rule says of that case: `colour` lists nothing, and `outer` lists the three colours after
its body.

*In what document it is written.* In the language spec, `docs/kernel-language.md` §5.3, lines 3530
to 3541, with the case of a cut at line 3595. It is the rule that is built today. The sentence the
user read is in no document: it was text proposed for the draft of 060.

*Why the rule is there.* (Measured later the same day, below: `both` and `existsOne`.) So that the
body of the caller can give the value before anything is listed. Listing is the last thing that is done. Over `rule one(?x: Colour) :- colour(?x), ?x <=>
green`, `colour` lists nothing, the body gives `green`, and nothing is listed at all.

*Why it was being written into the draft of 060.* On 2026-12-21 a paragraph on a cut was added to
§3, from the review of 077. The user asked what rule it is an exception to. The rule was then
written into the draft as well, in three versions, each longer than the one before.

*That was the wrong direction.* The rule is in the spec already, and no decision of the rewrite
changes it (§2.1; the review of 077, section 5, "Who fills, in way 2"). Decision 37 says that the
draft does not say again what the spec says: it points to it and writes only the difference. The
difference here is one thing: the rule that is called runs no test. So the draft should say less,
and not more. The paragraph on a cut goes out of §3 again, and so does the example `outer`, which
is an example of the spec's rule. The review's finding 3 stays closed: the draft no longer says a
part of the spec's rule without its case of a cut. The sentence on the amendment of 2026-12-10 in
the draft's change 4 to proposal 077 stays, and is read in reading 5.

*The text now proposed for §3.* It replaces every version above. Shown to the user 2026-12-22. Not
applied.

- *Draft now* (lines 237 to 245): "A call runs no test in the rule that it calls. The caller has
  proven each value that it passes, and a new variable has no value. Over `rule outer(?x: Colour)
  :- colour(?x)`, the goal `outer(?x)` answers the three colours. `outer`'s fill lists them once:
  `colour` is passed one of `outer`'s own typed columns, and runs no fill.

  A clause that holds a cut is the exception. There a rule that a goal calls runs its own fill, so
  that the cut comes after the values are listed. Over `rule pair(?l: List[Bool]) :- ?l <=> [?,
  ?]` and `rule firstPair(?l: List[Bool]) :- pair(?l), !`, the goal `firstPair(?l)` answers one
  list, `[true, true]`."
- *New:*

> **A rule tests nothing that it is passed at a typed column.** When a goal in the body of a
> clause runs, it passes its arguments to the rule that it names. That rule runs no test on an
> argument at a typed column. The clause that has the goal has proven each value that it passes
> there, and a new variable has no value.
>
> This proposal does not change which rule lists a value when one typed rule calls another.
> kernel-language §5.3 says it, with the case of a clause that holds a cut.

- *Why:* decision 37. The old text said a part of the spec's rule as an example, and then an
  exception to it. The new text says what this proposal changes, and points to the spec for what
  it does not change.

**The question.** Shall this short text be written into §3 of the draft, in place of lines 237 to
245?

**The user, 2026-12-22, seven messages after that.** "I can't understand - at first, we alreaduy
review 060.  You found inconsistence -- then show old and new test.    But why fill isn not
colled?"; "colour list nothing ?    Why ?"; "I.e.  compiler will not insert fill in colour() ?";
"How it determinate,  when insert fill and when  not insert fill. ?"; "Why you think,  that colour
should not run fill(). ?"; "Why we returning to 060 at all ?"; "But 060 is not about today,   it is
about haoe it shpould be."

*060 says how it should be.* The user is right, and the short text above is wrong for that reason:
it pointed to the spec, and the spec says what is built today. The draft has to state the rule in
its own words. What follows is the rule as it should be, why, and the text.

*Why we returned to 060.* The review of 077 found that one sentence of the draft of 060, "`colour`
… runs no fill", states a rule about the fill with no word of the cut, which 077 has by the user's
amendment of 2026-12-10. The fix was written into the draft and then rewritten four times, each
time without the reason for the rule. That reason is what the user asked for.

*Does the compiler leave the fill out of `colour`?* No. Every typed rule is stored with its fill.
Measured 2026-12-22 (`--mode functor`): the stored clause of `rule anyList(?l: List[Bool]) :- true`
has three goals more than its body. Two stand in front of the body, and one stands after it, the
fill.

*Then why does `colour` list nothing when `outer` calls it?* The goal that calls a rule says
whether the rule's fill runs. With each typed column the goal passes the provider of the column's
type, plain or with a mark. With the mark the fill of that column does nothing
(`rustland/anthill-core/src/kb/typing/trusted_columns.rs`). `colour(?x)` asked as a query passes it
plain, and `colour` lists. `colour(?x)` in the body of `outer` passes it marked, and `outer`'s own
fill lists.

*How is it decided?* At load, for each goal, from the text of the caller's clause. The mark is
passed where the argument is a typed variable of the caller's own rule head, or a part of one.
(Today's list is longer, kernel-language §5.3, lines 3537 to 3548: a literal, a construction of
such, and more. Those have nothing to list.) In a clause that holds a cut, no goal passes the
mark.

*Why should `colour` not run its fill there?* Because the fill must be the last thing that is
done with a variable. The draft's §1 says it of one rule: "The fill stands after the body. In
front of the body it would list a recursive type without end, before the body could refuse
anything." When `outer` calls `colour`, a fill that `colour` runs is a fill in the middle of
`outer`'s body. Measured 2026-12-22 on today's build
(`docs/measurements/077-review/fill-once.anthill`):

```anthill
rule anyList(?l: List[Bool]) :- true
rule isOne(?l: List[Bool]) :- ?l <=> [true]

rule both(?l: List[Bool]) :- anyList(?l), isOne(?l)
rule existsOne() :- anyList(?m), isOne(?m)
```

| goal | the variable passed to `anyList` | does `anyList` run its fill? | answers today (measured) |
|---|---|---|---|
| `both(?l)` | `?l`, a typed variable of `both`'s rule head | no | `[true]`, and the search ends |
| `existsOne()` | `?m`, a new variable | yes | `true`, and the search does not end: "search stopped at --max-steps", at 100 000 steps |

In `existsOne`, `anyList`'s fill lists the lists of booleans, smallest first, and `isOne` is asked
of each. One of them is `[true]`, and the listing never stops. In `both`, `anyList` lists nothing,
`isOne` gives `[true]`, and `both`'s fill finds a value and lists nothing. If every rule always
ran its fill, `both(?l)` would run as `existsOne()` does.

A second reason is cost, and it is the one the code names. The fill looks through a value to find
a part with no value. Run at every level of a recursion, that is a walk of the rest of the list at
every level. The review measured it (`077-review-after-060.md`, 3.1): `copyT` 28·n + 22 steps,
`copyV` 7·n² + 36·n + 22.

The rule is not new. Proposal 077 has it as the user's decision of 2026-11-27 (open question 8: "a
trusted call runs nothing"), with the amendment of 2026-12-10 for a cut. No decision of the
rewrite takes it back.

*A first program for this did not show it.* `rule viaNew(?r: List[Bool]) :- anyList(?m), ?m <=>
[true], ?r <=> ?m` answers `[true]` and ends. Its `?m` is new, and `<=>` joins it with `?r`, a
typed variable of the rule head, so today's load passes the mark there too. `existsOne` joins
`?m` with nothing.

*The one change to the draft of 060.*

- *Draft now* (§3, lines 237 to 245): "A call runs no test in the rule that it calls. The caller
  has proven each value that it passes, and a new variable has no value. Over `rule outer(?x:
  Colour) :- colour(?x)`, the goal `outer(?x)` answers the three colours. `outer`'s fill lists
  them once: `colour` is passed one of `outer`'s own typed columns, and runs no fill.

  A clause that holds a cut is the exception. There a rule that a goal calls runs its own fill, so
  that the cut comes after the values are listed. Over `rule pair(?l: List[Bool]) :- ?l <=> [?,
  ?]` and `rule firstPair(?l: List[Bool]) :- pair(?l), !`, the goal `firstPair(?l)` answers one
  list, `[true, true]`."
- *New:*

> A rule that a goal calls runs no test on what it is passed at a typed column. The caller has
> proven each value that it passes there, and a new variable has no value.
>
> **Which fill lists a value.** Every typed rule has its fill, and the fill stands after the body
> (§1). If a goal passes a typed variable of its own rule head, or a part of one, to a typed
> column of the rule that it calls, that rule does not run its fill there. The caller's fill lists
> the value, after the caller's whole body. So the goals that follow can still give the value.
>
> ```anthill
> rule anyList(?l: List[Bool]) :- true
> rule isOne(?l: List[Bool]) :- ?l <=> [true]
> rule both(?l: List[Bool]) :- anyList(?l), isOne(?l)
> ```
>
> `both(?l)` answers `[true]`. `?l` is a typed variable of `both`'s rule head, so `anyList` and
> `isOne` do not run their fills. `isOne` gives the value, and `both`'s fill has nothing to list.
> If `anyList` ran its fill, it would list the lists of booleans without end, before `isOne`
> could give the value.
>
> **In a clause that holds a cut, a rule that is called does run its fill.** A cut keeps the first
> answer of the goals before it. What a fill lists after the cut, the cut does not drop. So the
> values are listed before the cut.
>
> ```anthill
> rule anyBool(?b: Bool) :- true
> rule firstBool(?b: Bool) :- anyBool(?b), !
> ```
>
> `firstBool(?b)` answers `true`: `anyBool`'s fill lists `true` and `false`, and the cut keeps the
> first.

- *Why:* the old text gave the rule as one example, with no reason, and then an exception to it.
  The new text states the rule as it should be, gives its reason, and shows it on a program whose
  answers are measured. Then it states the case of a cut, with its reason and a measured program.

**The question.** Shall "New" be written into §3 of the draft, in place of lines 237 to 245?

**The user, 2026-12-22, on that:** "I can't understand.  When we add new behavious  when fill() run
or not run, we changed written rule.  We introduce new behaviour which is not written ?!!!"

*The user is right, and the gap is in the rule itself.*

- *What is written.* "The rule" of the draft, item 1, approved 2026-12-21: "If `?x` has no value
  when the body ends, the column's fill gives it each value of `T`, one answer per value." §1 says
  the same. Neither has a condition: by these words every typed rule lists.
- *What happens.* When `outer` calls `colour(?x)`, `colour`'s fill does not run, and `outer`'s
  does. In a clause that holds a cut, the rule that is called does run its fill.
- *So the behaviour is not in the written rule.* It is not new. It is built since 2026-11-24
  (WI-20261124-YFD7F), and proposal 077 has it as the user's decision of 2026-11-27 and amendment
  of 2026-12-10. But the rule of 060 never said it. One example sentence of §3 did, with no
  reason. That sentence is all there was.
- *It is a behaviour, and not only a saving of steps.* `both(?l)` ends with it, and would not end
  without it (measured on `existsOne()`, above). So it has to be written in the rule.

*Two ways to make the rule and the behaviour agree.*

| | what is written | what happens | what it costs |
|---|---|---|---|
| way 1 | the rule gets one more item, shown below | as today | the rule has seven items |
| way 2 | the rule stays as it is | every typed rule always runs its fill. No word on a cut is needed | `both(?l)` no longer ends, as `existsOne()` today. A typed rule that copies a list of n elements walks the list at every level: about 3.5·n² steps where it takes 28·n today (the review of 077, 3.1) |

Recommended: way 1. It writes down what the user decided on 2026-11-27, with its reason.

*Way 1: the old and the new text.*

- *"The rule" now:* six items. Item 1 ends "If `?x` has no value when the body ends, the column's
  fill gives it each value of `T`, one answer per value." No item says which fill.
- *New:* the six items stay word for word, and a seventh comes after them:

> 7. **One fill lists a value, and it runs last.** In `rule outer(?x: Colour) :- colour(?x)` both
>    rules have a fill for `?x`. Only `outer`'s runs, after `outer`'s whole body. In general: if a
>    goal passes on a typed variable of its own rule head, the rule that it calls runs no fill for
>    it. In a clause that holds a cut, the rule that is called does run its fill (§3).

- *§3:* the text "New" above, in place of lines 237 to 245. It has the reason, and the two
  programs with their measured answers.
- *Why:* the behaviour is decided and built, and the rule did not say it. A rule that does not say
  what happens is the fault the user names.

**The question.** Shall item 7 be added to "The rule" of the draft, and "New" be written into its
§3?

**The user, 2026-12-22, then:** "And the main question -- WHY ?!!!" and "WHAT IS THE REASON,   THAT
YOU DECIDED NOT TO RUN FILL ?!!"

*The reason is cost: the fill walks the whole value.* A fill has to look through a value to find a
part that has no value. If every rule runs its fill, a rule that goes down a list walks the rest
of the list at every level: about n² steps for a list of n elements. If the fill runs once, in
the outermost rule, it is about n steps.

The reason as it was written when this was built
(`rustland/anthill-core/src/kb/typing/trusted_columns.rs`, the head of the file): a typed column
"runs two goals at every call: the guard in front of the body, and the fill after it, which walks
a ground value whole. A recursion on a part of a value its clause has already checked walked that
part again at every level — `mem(?x, ?l: List[T = Int64])` on its own tail was quadratic in
steps."

Measured on today's build (the review of 077, 3.1), for a list of 64 elements:

| rule | what runs inside the recursion | steps |
|---|---|---:|
| `copyT` | nothing: the inner call passes on the rule's own typed variables | 1 814 |
| `copyV` | a fill and a test at every level | 30 998 |

In the new 060 the test in the rule that is called is gone, and the walk of the fill stays. So a
fill at every level would cost about half of `copyV`, still n² (read from the two counts; not
measured apart).

*Who decided it, and when.* It was not decided in this review. It was built on 2026-11-24, in
ticket WI-20261124-YFD7F, where Claude proposed it for this reason. The user approved it on
2026-11-27 in proposal 077, open question 8: "a trusted call runs nothing; a call that is not
trusted runs the deep `check` in front of its body and the `fill` after it." The fault of this
review is that the behaviour stood in the draft of 060 as one example, with no reason, and that
the reason was not given when the user first asked.

*A second effect, measured only on 2026-12-22:* with it `both(?l)` ends, and without it it would
not (`existsOne()`, above).

**The question, in its plain form.** Which should 060 say: way 1, the fill of a rule that is
called does not run for a typed variable of the caller's rule head, written into the rule with
this reason; or way 2, every typed rule always runs its fill?

**The user, 2026-12-22, then:** "But ehy the fill walk the code valuer ?!!"

*Why the fill walks a value.* A bound value can still have a part with no value, and the fill is
what lists that part. To find such a part it goes through the value.

```anthill
rule pair(?l: List[Bool]) :- ?l <=> [?, ?]
```

The body gives `?l` a value: a list of two cells, and neither cell has a value. The fill goes into
the list, finds the two cells and lists them. `m.pair(?l)` answers four lists (measured
2026-12-21, `docs/measurements/077-review/cut-today.txt`).

For a complete list, `[1, 2, …, n]`, the fill goes through all n cells in the same way, and finds
nothing. It cannot know that before it has looked. The engine keeps no mark on a value that says
"no part of this is unbound": its own test for that (`value_is_ground`,
`rustland/anthill-core/src/kb/resolve.rs`) is a walk of the value too.

How it is built (`rustland/anthill-core/src/kb/fill_derive.rs`, the head of the file): the fill of
a sort is one clause for each constructor. For `List` that is one clause for the empty list and
one for a cell, and the clause for a cell fills the tail and then the head. An unbound variable
meets every clause, and so the values are listed. A bound list meets the clause of its own
constructor, and is followed to its end.

Today the same walk is also the test of a bound value: a value that meets no clause fails. In the
new 060 the test goes (decision 3: "fill should list"). The walk would stay, only to find a part
with no value.

*What follows.* The walk is the reason the fill was switched off in a rule that is called. If the
fill did not walk a bound value, that reason would be gone, and every typed rule could run its
fill at the cost of one look at the variable. The review of 077 names this point as finding 4
("The draft does not say how the fill learns that a value has no unbound part") and did not ask
it.

*An outline of such a fill, not worked out.* The load sees each place where a typed value gets a
part with no value: a new variable written at a typed position. In `pair` they are the two `?` of
`[?, ?]`. In `twoColours([red, ?c])` it is `?c`. A fill for that one variable can be set there, at
load. Then the fill of a column looks at its variable alone: with no value it lists, and with a
value it does nothing. Three things this outline does not answer yet: a value that comes from an
untyped rule and has a part with no value (it is walked there in any case, by the test of decision
38); the search that does not end where a rule that is called lists before the next goal
(`existsOne()`, and `both(?l)` if every rule ran its fill); and a clause that holds a cut.

**The question.** Shall this be worked out next, before way 1 or way 2 is chosen: a fill that does
not walk a bound value?


### 2.39 The fill does not walk a value (the user, 2026-12-22: decision 39)

**1. The decision, in the user's words.** "When we discovered, that fill walk the code value,  we
reorganize 060,  that any typed value is checked,  so the next step - is remove walking of the
value from fill". And: "And for alread filled logical variable -  fill should be noop".

How the user came to it (§2.38 has each answer): "WHAT IS THE REASON,   THAT  YOU DECIDED NOT TO
RUN FILL ?!!", answered: the cost, the fill walks the whole value. Then: "But ehy the fill walk the
code valuer ?!!", answered: to find a part that has no value.

**2. The rule.**

> The fill of a typed variable looks at the variable alone. If the variable has no value when the
> body ends, the fill lists the values of its type. If it has a value, the fill does nothing. No
> fill goes into a value.

**3. What the fill does today (measured 2026-12-22).**
`docs/measurements/077-review/fill-nowalk.anthill`, the whole file:

```anthill
namespace m
  import anthill.prelude.{List, Bool}

  rule anyBools(?l: List[Bool]) :- true          -- the body gives ?l no value

  -- the clause itself writes two new variables inside a typed value
  rule twoCells(?l: List[Bool]) :- ?l <=> [?, ?]

  -- an untyped rule gives a list with one cell that has no value
  rule srcOpen(?r) :- ?r <=> [true, ?]

  -- a typed rule head over that untyped rule
  rule ownOpen(?l: List[Bool]) :- srcOpen(?l)
end
```

| goal | answers today | how |
|---|---|---|
| `anyBools([true, ?c])` | `?c` is `true`, `false` | `?l` has the value `[true, ?c]`. The fill of `?l` goes into the list, finds `?c` and lists it |
| `twoCells(?l)` | four lists | the body gives `?l` the value `[?, ?]`. The fill of `?l` goes into the list and lists both cells |
| `ownOpen(?l)` | `[true, true]`, `[true, false]` | `srcOpen` gives `[true, ?]`. The fill of `?l` goes into the list and lists the cell |
| `srcOpen(?r)` | `[true, ?]`, once | no fill: the rule has no written type |

So today the fill of a column lists every part with no value that is inside the column's value. To
find such a part it walks the value, and it walks a complete value in the same way.

**4. What changes.** After decision 39 the fill of `?l` does nothing in the three typed goals:
`?l` has a value there. So the part with no value is no longer listed by it.

| goal | the part with no value | who wrote it |
|---|---|---|
| `anyBools([true, ?c])` | `?c` | the query. It is a new variable of the query, inside a value |
| `twoCells(?l)` | the two `?` | the clause of `twoCells`. They are new variables of its body |
| `ownOpen(?l)` | the second cell | the untyped rule `srcOpen` |

**5. A new variable that has a type gets a fill of its own (a correction, to keep the approved
answers).** The approved §1 of the draft says that the part is listed: its table has
"`twoColours([red, ?c])` | `?c` is `red`, `green`, `blue`". So `?c` stays listed. What lists it
can no longer be the fill of the column. It is a fill of `?c` itself:

> A new variable of a body to which the typing gives a type has a fill too. It stands after the
> body of the clause that writes the variable, or after the goals of the query. It is the fill of
> that one variable: with no value it lists, and with a value it does nothing.

The load sets this fill: it sees each new variable of a clause and knows its type (kernel-language
§5.3, the typing of a clause). When the program runs, nothing looks into a value.

| goal | after decision 39 and this rule | answers |
|---|---|---|
| `anyBools([true, ?c])` | the fill of `?l` does nothing. The query's fill of `?c` lists | `?c` is `true`, `false`, as today |
| `twoCells(?l)` | the fill of `?l` does nothing. The clause's fills of the two `?` list | four lists, as today |

The other way would be that nothing lists such a variable: `anyBools([true, ?c])` would answer
once, with `?c` having no value. That changes an answer the approved text gives, so it is not what
is written below. This is read from the rules: the new fill is not built.

**6. The text of the draft: old and new.** Not applied.

*"The rule", item 1.*

- *Draft now:* "1. **The type tests and lists.** A value that nothing proves is tested before `?x`
  gets it, and `?x` gets it only if the test holds. Such a value comes from an untyped column, or
  from `<=>` with a value that has no proof (§3). A proven value is not tested. If `?x` has no
  value when the body ends, the column's fill gives it each value of `T`, one answer per value."
- *New:* the same, and after it: "If `?x` has a value, the fill does nothing: no fill looks into a
  value. A new variable of the body that has a type is listed in the same way (§1)."

*§1, the first paragraph.*

- *Draft now:* "It lists: if `?x` has no value when the body ends, the fill of `T` gives it each
  value of `T`."
- *New:* "It lists: if `?x` has no value when the body ends, the fill of `T` gives it each value of
  `T`. If `?x` has a value, the fill does nothing. It does not look into the value."

*§1, the third line of the table.*

- *Draft now:* "| `twoColours([red, ?c])` | `?c` is `red`, `green`, `blue` | the load has proven
  `red`, and the fill lists `?c` |"
- *New:* "| `twoColours([red, ?c])` | `?c` is `red`, `green`, `blue` | nothing: `?l` has a value.
  `?c` has a fill of its own (below) |"

*§1, a new paragraph after the sentence "None of the three goals tests a value …".*

> **A new variable has a fill of its own.** In `twoColours([red, ?c])` the query writes `?c`, a new
> variable, inside a value. The typing gives `?c` the type `Colour` (§3). So `?c` has a fill too,
> after the goals of the query. It has no value then, and the fill lists the three colours. The
> same holds in a clause. Over `rule twoCells(?l: List[Bool]) :- ?l <=> [?, ?]`, each `?` is a new
> variable of type `Bool` with a fill after the body, and `twoCells(?l)` answers four lists. The
> load sets these fills. When the program runs, nothing looks into a value to find a part with no
> value.

*Why:* decision 39. The fill of a column no longer finds a part with no value, so the text says
what lists such a part.

**7. What comes next, one point at a time. Not asked here.**

- *A part with no value that an untyped rule wrote* (`ownOpen`). Today the fill of the typed rule
  head lists it. After decision 39 no fill does: the cell has no type where it is written. By
  decision 38 the cell is tested when it gets a value. So `ownOpen(?l)` would answer `[true, ?]`
  once, with the cell open, where it answers two lists today. To be shown and confirmed.
- *Which fill runs when a typed rule calls a typed rule* (§2.38, ways 1 and 2). The cost was the
  reason for way 1, and the walk is gone. What is left is the order: `both(?l)` ends today, and
  `existsOne()` does not. And the cut. The question is asked again, without the cost.
- *Proposal 077.* Its `fill` rule of a type stays the rule that makes the values of the type. It
  is asked only of a variable with no value. The change to 077 is written when the points above
  are decided.
- *The review of 077, finding 4* ("The draft does not say how the fill learns that a value has no
  unbound part") is closed by decision 39: the fill does not ask.

**8. The question.** Shall the four changes of point 6 be written into the draft?

### 2.40 A fill for every typed variable: for a column too, or only where the variable is new (asked 2026-12-22)

**1. The user's question.** After §2.39: "Yes, you discovered a hole in 060.  Let think -- so, we
add fill for all typed logical variables,  both coming fron arguments (i.e. columns) and
introduced as new in rule?"

**2. The short answer.** For a new variable: yes, that is the fill of §2.39, point 5. For a
column: once new variables have fills, a column needs none. The reason is point 3.

**3. A column's variable is always somebody's new variable.** A column gets its variable from the
goal that calls the rule. What that goal passes is one of three things:

- a variable of its own rule head: then follow it one clause further out;
- a new variable of its own body: that clause has a fill for it;
- a value: then each variable in it is one of the two above.

The chain ends at a clause that writes the variable as a new one, or at the query, where every
variable is new. So every variable that reaches a column has a fill in the clause, or the query,
where it is new. A fill at the column lists nothing more. It lists the same values earlier.

*The user, 2026-12-22:* "Sorry,   I can't understand - what mean its variableits a callers.   Wh
can have call.  anyList(?x)"

*In plain words.* In `rule anyList(?l: List[Bool]) :- true`, `?l` is only a name inside the rule.
When a goal `anyList(?x)` runs, `?l` is the `?x` of whoever wrote that goal. The rule did not make
the variable. The one who wrote `anyList(?x)` did, and the fill stands there. Three places that
can write the goal:

| who writes the goal | where the variable is new | where its fill stands |
|---|---|---|
| a query: `anyList(?x)` | in the query | after the query's goal. `?x` has no value then, so the fill lists `[]`, `[true]`, `[false]`, …, the answers of today |
| `rule existsOne() :- anyList(?m), isOne(?m)` | in `existsOne` | after `existsOne`'s body |
| `rule both(?l: List[Bool]) :- anyList(?l), isOne(?l)`, asked as the query `both(?x)` | in the query. `both` only passes it on | after the query's goal |

In each of them the variable has one fill. So `anyList` itself needs none.

**4. The two ways, on one program.**

```anthill
rule colour(?x: Colour) :- true
rule outer(?x: Colour) :- colour(?x)
```

The query `outer(?x)`:

| | the fills that stand for the one variable | which of them lists |
|---|---|---|
| way B: a fill for each column and for each new variable | three: at `colour`'s column, at `outer`'s column, and for `?x`, new in the query | `colour`'s, the innermost: its body ends first. The other two find a value |
| way C: a fill only where the variable is new | one: for `?x`, in the query | that one, after the query's goal |

Both answer the three colours.

**5. Where the two ways differ: a later goal gives the value.**

```anthill
rule anyList(?l: List[Bool]) :- true
rule isOne(?l: List[Bool]) :- ?l <=> [true]
rule both(?l: List[Bool]) :- anyList(?l), isOne(?l)
```

The query `both(?l)`:

- *Way B.* `anyList`'s body ends, and `?l` has no value. The fill at `anyList`'s column lists the
  lists of booleans, smallest first, without end. `isOne` is asked of each. The answer `[true]`
  comes, and the search does not end. Measured today on a goal where the rule that is called does
  list: `existsOne()` stops at the step limit (`fill-once-today.txt`).
- *Way C.* No fill stands at `anyList`'s column. `isOne` gives `?l` the value `[true]`. After the
  query's goal, the fill of `?l` finds a value and does nothing. One answer, and the search ends.

**6. Today's build is way B with a switch.** Every column has a fill, and a goal that passes on a
typed variable of its own rule head switches the fill of the rule that it calls off (§2.38). That
switch is the behaviour that the rule of 060 does not write. In way C there is nothing to switch:
the load sets one fill for each variable, in one place.

**7. Recommended: way C.** *(Taken back the same day: point 10.)*

> A typed variable is listed where it is new. The load sets one fill for each new variable of a
> clause that has a type, after the body of that clause, and for each variable of a query, after
> its goals. With no value the fill lists the values of the type. With a value it does nothing. A
> rule head's column has no fill. The variable at a column is written by the goal that calls the
> rule, and it has its fill where it is written.

What it gives:

- Which fill runs is decided at load, and it is written. No mark passes from a goal to a rule,
  and no fill is switched off.
- Listing is the last thing that is done with a variable: after the whole body of the clause that
  wrote it.
- No fill looks into a value (decision 39).

What it changes, beside §2.39:

| what | today | way C |
|---|---|---|
| "The rule", item 1, and §1 of the draft | "the column's fill gives it each value" | the column gives the variable its type, and the clause that writes the variable lists it. The answers of §1's table stay |
| `existsOne()`, over `rule existsOne() :- anyList(?m), isOne(?m)` | `true`, and the search does not end (measured) | `true`, and the search ends: `?m` is listed after `isOne(?m)`, and has a value then |
| the rule for a clause that holds a cut (077, amended 2026-12-10) | the rule that is called runs its fill | not needed as a rule: there is no fill to switch. `firstPair(?l)` still answers one list: the two cells are new in `pair`, and are listed when `pair`'s body ends, before the cut |
| `firstBool(?b)`, over `rule firstBool(?b: Bool) :- anyBool(?b), !` | `true` (measured) | `true`, `false`: `?b` is new in the query, and is listed after the cut |

The last line is a change of an answer. It is the next point to show, with the cut. All of "way
C" is read from the rules: it is not built.

**8. The question.** Shall the fill stand only where a variable is new, with no fill for a column
(way C)? Or for each column too (way B)? *(Not answered. It is no question: point 10.)*

**9. The user's questions to points 5 and 7 (2026-12-22).**

*To the sentence "its variable is the caller's":* "Sorry,   I can't understand - what mean its
variableits a callers.   Wh can have call.  anyList(?x)". And: "anyList( ?x:  List)". Point 3 has
the plain words now. The call on today's build (measured, `fill-once.anthill`):

| query | answers today |
|---|---|
| `anyList(?x)` | `nil`, `[true]`, `[false]`, `[true, true]`, …, without end |
| `anyList(?x: List[Bool])` | the same |
| `anyList(?x: List)` | refused: "the query's typed variable `?x: List` leaves a type parameter unwritten … write the type in full" |

*To point 5:* "I can't understand "anyList's column lists the lists of booleans without end, before
isOne runs. The answer [true] comes, and the search does not end."     I think we have
compositioms oflazy streams.   If we call both(?l),  than anyList will call fill for ?l,  assign
to concrete ?l value v0,  than isOne fill will do nothing, then during pulling next value of ?l,
we can go to anyList again and fill in anyList will return the second value of list, ...  etc".
And: "Is it now how query records are composed ?"

Yes, to both. It runs as the user says, one value at a time, and today's build gives its answers
in that way too. My sentence was wrong in its wording: `anyList` does not list all the lists
before `isOne` runs. `both(?l)`, step by step, when `anyList` runs its fill:

| step | what happens |
|---|---|
| 1 | `anyList`'s body ends, and `?l` has no value. `anyList`'s fill gives the first list, `nil` |
| 2 | `isOne(nil)`: `nil <=> [true]` does not hold. The search goes back to the fill |
| 3 | the fill gives the second list, `[true]`. `isOne([true])` holds. `isOne`'s fill does nothing: `?l` has a value. The reader gets the answer `[true]` |
| 4 | the reader asks for the next answer. The fill gives `[false]`, and `isOne` refuses it. Then `[true, true]`. And so on |

What "the search does not end" meant: after `[true]` no other list passes `isOne`, and the lists
have no end. A reader that takes one answer has `[true]` and stops. A reader that asks for a
second answer waits without end.

Measured today, where the same order already runs (the variable is new, so `anyList` lists):

- `anyList(?x)`, three answers asked: `nil`, `[true]`, `[false]`, "more exist", and the run ends.
  The lists have no end, and the reader took three.
- `existsOne()`, over `rule existsOne() :- anyList(?m), isOne(?m)`: `true`. Then the command looks
  for one more answer, to say whether more exist, and stops at its step limit: "a missing answer
  is UNDECIDED, not refuted".

**10. Way C is taken back. It is no question.** I recommended it before I had checked it against
what is decided. It departs three times:

- The approved rule, item 1: "If `?x` has no value when the body ends, the column's fill gives it
  each value of `T`". Way C takes the column's fill away.
- Decision 7 (§2.4): "The callee has no guard and no check in front: only the fill after its body."
- The user's amendment of 2026-12-10 (proposal 077, open question 8): the fill of a rule that is
  called is not moved past a cut. Way C moves it: over `rule firstBool(?b: Bool) :- anyBool(?b), !`,
  `firstBool(?b)` answers `true` today (measured), and would answer `true`, `false`.

And the user's own words are way B: "we add fill for all typed logical variables,  both coming
fron arguments (i.e. columns) and introduced as new in rule", and "for alread filled logical
variable -  fill should be noop".

One thing is no reason against way C, measured: a goal that needs the value waits for it.
`docs/measurements/077-review/fill-order.anthill`:

```anthill
rule anyBools(?l: List[Bool]) :- true
rule lenNew(?n: Int64) :- anyBools(?m), List.length(?m, ?n)
rule lenHead(?l: List[Bool], ?n: Int64) :- anyBools(?l), List.length(?l, ?n)
```

Today `anyBools` lists `?m` in `lenNew`, and does not list `?l` in `lenHead`. `lenHead(?l, ?n)`
answers `nil` and `0`, `[true]` and `1`, `[false]` and `1`, …: `List.length` waits until
`lenHead`'s fill has given `?l` a value.

**11. The rule (way B, the user's).**

> Every typed variable of a clause has a fill: the variable of each typed column, and each new
> variable of the body to which the typing gives a type. A fill stands after the body of its
> clause. It looks at its variable alone. With no value it lists the values of the type. With a
> value it does nothing. A query's variables have their fills after the query's goals.

No fill is switched off, and no goal passes a mark to the rule that it calls.

*What it takes back.* Proposal 077, open question 8, decided 2026-11-27: "a trusted call runs
nothing". For the fill this goes: a rule that is called runs its fill. The reason for the decision
was the cost of the walk (§2.38), and decision 39 removes the walk. The amendment of 2026-12-10
needs no rule of its own: a rule that is called lists before a cut of its caller, always.

**12. What the rule answers, beside today.** The answers of today are measured (`fill-order`,
`fill-once`, `cut-bool`, `cut`, each with its `-today.txt`). Which fill gives them today is read
from the code. The last column is read from the rule: it is not built.

| the rules | goal | today | the rule |
|---|---|---|---|
| `rule colour(?x: Colour) :- true`, `rule outer(?x: Colour) :- colour(?x)` | `outer(?x)` | `red`, `green`, `blue`. `outer`'s fill lists, and `colour`'s is switched off | the same answers. `colour`'s fill lists when `colour`'s body ends. `outer`'s fill finds a value, and does nothing |
| `rule firstBool(?b: Bool) :- anyBool(?b), !` | `firstBool(?b)` | `true`, by the exception for a cut | `true`, by the rule itself: `anyBool` lists when its body ends, before the cut |
| `rule pair(?l: List[Bool]) :- ?l <=> [?, ?]`, `rule firstPair(?l: List[Bool]) :- pair(?l), !` | `firstPair(?l)` | `[true, true]`, by the exception for a cut | `[true, true]`, by the rule itself: the two `?` are new in `pair`, and are listed when `pair`'s body ends |
| `rule lenNew(?n: Int64) :- anyBools(?m), List.length(?m, ?n)` | `lenNew(?n)` | `0`, `1`, `2`, … | the same |
| `rule lenHead(?l: List[Bool], ?n: Int64) :- anyBools(?l), List.length(?l, ?n)` | `lenHead(?l, ?n)` | `nil` and `0`, `[true]` and `1`, … | the same answers. `anyBools` lists, and then `List.length` runs |
| `rule existsOne() :- anyList(?m), isOne(?m)` | `existsOne()` | `true`. A second answer is looked for without end | the same |
| `rule both(?l: List[Bool]) :- anyList(?l), isOne(?l)` | `both(?l)` | `[true]`, and the search ends: `anyList`'s fill is switched off | `[true]`. A second answer is looked for without end, as in `existsOne` |

The last line is the one change. A program that wants the search to end writes `isOne(?l)` first,
or leaves `anyList(?l)` out: the rule head says already that `?l` is a list of booleans.

**13. The text of the draft: old and new. Not applied.** The four changes of §2.39, point 6, stand
as shown. Three more:

*(a) §3, the paragraph that begins "A call runs no test".*

- *Draft now:* "A call runs no test in the rule that it calls. The caller has proven each value
  that it passes, and a new variable has no value. Over `rule outer(?x: Colour) :- colour(?x)`,
  the goal `outer(?x)` answers the three colours. `outer`'s fill lists them once: `colour` is
  passed one of `outer`'s own typed columns, and runs no fill."
- *New:* "A goal that calls a typed rule tests nothing: the load has proven each value that the
  goal passes. The rule that is called runs its fill, as every typed rule does. Over `rule
  outer(?x: Colour) :- colour(?x)`, the goal `outer(?x)` answers the three colours. `colour`'s
  fill lists them when `colour`'s body ends. `outer`'s fill finds a value then, and does nothing."
- *Why:* "runs no fill" was a behaviour that "The rule" does not write. The user, 2026-12-22: "We
  introduce new behaviour which is not written ?!!!"

*(b) §3, the paragraph that begins "A clause that holds a cut is the exception".*

- *Draft now:* "A clause that holds a cut is the exception. There a rule that a goal calls runs
  its own fill, so that the cut comes after the values are listed. Over `rule pair(?l: List[Bool])
  :- ?l <=> [?, ?]` and `rule firstPair(?l: List[Bool]) :- pair(?l), !`, the goal `firstPair(?l)`
  answers one list, `[true, true]`."
- *New:* "The same holds in a clause with a cut. Over `rule pair(?l: List[Bool]) :- ?l <=> [?, ?]`
  and `rule firstPair(?l: List[Bool]) :- pair(?l), !`, the goal `firstPair(?l)` answers one list,
  `[true, true]`. `pair` lists its two new variables when its body ends, and the cut comes after
  that."
- *Why:* there is no exception left. The rule itself gives the answer of the amendment of
  2026-12-10.

*(c) "Changes to proposal 077", change 4, the middle of its new text.*

- *Draft now:* "A call that passes a proven value runs nothing, as a trusted call does. A call
  that passes a new variable runs no `check`. It runs the `fill` after the body, if the variable
  has no value then. The `check` runs where a typed variable takes a value that nothing proves,
  before the variable gets it (user, 2026-12-21). The amendment of 2026-12-10 stays for the
  `fill`: in a clause holding a cut the callee runs its `fill`. It runs no `check` there: the
  value is proven."
- *New:* "No call runs a `check` in front of a body. The `check` runs where a typed variable takes
  a value that nothing proves, before the variable gets it (user, 2026-12-21). Every typed rule
  runs its `fill` after its body. The `fill` does not walk a value: for a variable that has a
  value it does nothing (user, 2026-12-22). So no call is trusted for the `fill`, and the
  amendment of 2026-12-10 needs no rule of its own: a rule that is called lists before a cut of
  its caller."
- *Why:* decision 39, and point 11.

*(Not answered. Decision 40 takes the fill at a column away: §2.41, §2.42.)*

**14. The question.** Shall the rule of point 11 be written into the draft, as the seven changes:
the four of §2.39, point 6, and the three of point 13?

### 2.41 A search that waits without end: today, and the ways to fix it (brainstorm, 2026-12-22)

Nothing here is decided. The seven changes of §2.40, point 14, are held until it is.

**1. The user's questions.** To §2.40, point 12, the line of `both(?l)`: "Hmm,  why second answer
without the end ?" Then: "Let brainstorm,  is it possible to fix such situations.   At first - are
infinite stream, which filter-out all values and have non-stopped wait,  is possible ?" And: "(is
possible now?)"

**2. Why the second answer has no end.** The lists of booleans have no end. After `[true]`, the
fill gives the next list, and `isOne` refuses it. There is always a next list. To say "no more
answers", the search would have to come to the last list, and there is none. In Scala it is
`LazyList.from(0).filter(_ == 1)`: the first element is `1`, and the second never comes.

Measured today, the same two goals over a type with two values and over a type without end
(`docs/measurements/077-review/fill-finite.anthill`; the variable is new, so the first goal lists):

| rule | goal | answers today |
|---|---|---|
| `rule existsTrue() :- anyBool(?c), isTrue(?c)` | `existsTrue()` | `true`, "1 solution(s)", and the search ends |
| `rule existsOne() :- anyList(?m), isOne(?m)` | `existsOne()` | `true`, and the search stops at the step limit: "UNDECIDED, not refuted" |

**3. Is it possible today? Yes.** `docs/measurements/077-review/fill-endless.anthill`, the whole
file:

```anthill
namespace m
  import anthill.prelude.{List, Bool, Int64}

  rule anyList(?l: List[Bool]) :- true          -- the body gives ?l no value
  rule isOne(?l: List[Bool]) :- ?l <=> [true]
  rule isNil(?l: List[Bool]) :- ?l <=> nil

  -- No list is [true] and nil, so every list is refused.
  -- ?m is new: today anyList lists it, before isOne and isNil run.
  rule existsNone() :- anyList(?m), isOne(?m), isNil(?m)

  -- The same three goals. ?l is typed by bothNone's own rule head: today anyList does not list it.
  rule bothNone(?l: List[Bool]) :- anyList(?l), isOne(?l), isNil(?l)

  -- A test that needs the whole value: List.length waits until ?l has a value.
  rule lenIsOne(?l: List[Bool]) :- List.length(?l, ?n), ?n <=> 1
end
```

| goal | answers today | does the search end |
|---|---|---|
| `existsNone()` | none | no. It stops at the step limit: "UNDECIDED, not refuted" |
| `bothNone(?l)` | none | yes: "no solutions" |
| `lenIsOne(?l)` | `[true]`, `[false]` | no. It stops at the depth limit: "UNDECIDED, not refuted" |

- `existsNone`: `?m` is new, so `anyList` lists it before `isOne` and `isNil` run. Every list is
  refused, and the lists have no end.
- `bothNone`: the same three goals. The rule head types `?l`, so today `anyList` does not list.
  `isOne` gives `[true]`, `isNil` refuses it, nothing was listed, and the search ends.
- `lenIsOne`: `List.length` needs a whole list, so it waits. `lenIsOne`'s fill lists, and
  `List.length` tests each list. After the two lists of length one, longer lists follow without
  end.

What stops such a search today is a limit of the reader: the most steps of the whole search
(`--max-steps`), and the deepest that a goal may be nested (`--max-depth`, 100 if not given). Each
says "UNDECIDED, not refuted".

**4. Can it be fixed? Not in every case.** In `lenIsOne` the test is an operation, and it needs a
whole list. The search cannot know that no longer list has length 1. Nothing can tell, for every
test, whether a stream without end has one more value that passes. Only a limit ends such a
search, and its answer is "undecided".

**5. Where it can be fixed: the later goal gives the value.** `isOne` needs no list: `?l <=> [true]`
gives one. If the listing waits until `isOne` has run, nothing is listed at all. That is why
`bothNone` ends today. Ideas to make the listing wait. None is worked out.

| | the idea | `existsOne()`, `existsNone()`, `both(?l)` | what it costs |
|---|---|---|---|
| 1 | *The program orders its goals.* It writes the goal that gives the value first. The load points at the cases where it is certain: a goal that lists a type without end, and a later goal that has the same variable | they end if the program is written so | The load must know that the body of the rule that is called gives the variable no value. Few cases are certain |
| 2 | *List last.* The fill of a variable runs after all the goals in which the variable is written, and not after the first of them (point 8 has the steps). Constraint solvers work so: first every condition, then the listing | all three end | It has to be written into "The rule", for every variable. Today's build does it for a variable that the rule head types, and not for a new variable. A cut needs a decision: over `rule firstBool(?b: Bool) :- anyBool(?b), !`, `firstBool(?b)` would answer `true`, `false` |
| 3 | *List one layer.* The fill gives `nil` or `cons(?h, ?t)`, and `?h`, `?t` are listed later. `isOne` then gives `?h` and `?t`. Both constructors are tried, and the search ends | all three end | A new kind of fill, with parts that wait to be listed. It is idea 2 inside a value. A cut commits to the outer constructor only |
| 4 | *A limit of the reader.* What exists today: steps and depth | they stop, "UNDECIDED" | It is a guard, and no fix |

**6. My view.** Idea 2. It makes the three goals end, it is decided at load, and it is the known
way. Decided at load, it reads: a typed variable is listed in the clause where it is new, after
that clause's body. That is what §2.40 calls way C. I took way C back because it departs from
the approved text ("the column's fill gives it each value"), from decision 7, and from the wording
of the amendment of 2026-12-10. The example of that amendment keeps its answer under it:
`firstPair(?l)` answers `[true, true]` alone, since the two cells are new in `pair`. `firstBool`
does not keep its answer. With idea 2 the approved text changes, and that is the user's call.

**7. The question.** Which idea shall be worked out with programs: idea 2, list last?

**8. What "list last" means (the user, 2026-12-22).** "2 - I can't understand,   what mean: List
last: a variable is listed after the goals that have it have run." The sentence could not be read.
In plain words:

"To list a variable" means: its fill gives it the values of its type, one after another. "List
last" means: the fill runs after all the goals in which the variable is written, and not after the
first of them.

```anthill
rule anyList(?l: List[Bool]) :- true
rule isOne(?l: List[Bool]) :- ?l <=> [true]
rule existsOne() :- anyList(?m), isOne(?m)
```

`?m` is written in two goals: `anyList(?m)` and `isOne(?m)`.

*Today: the fill runs after the first goal* (measured: `existsOne()` answers `true`, and the search
stops at the step limit).

| step | what happens |
|---|---|
| 1 | `anyList(?m)` runs. Its body gives `?m` no value. Its fill gives `?m` the first list, `nil` |
| 2 | `isOne(?m)` runs with `nil`, and refuses it |
| 3 | The search goes back to the fill, which gives the next list. And so on, without end |

*List last: the fill runs after both goals* (read from the idea: not built for a new variable).

| step | what happens |
|---|---|
| 1 | `anyList(?m)` runs. Its body gives `?m` no value. Nothing is listed: `?m` still has no value |
| 2 | `isOne(?m)` runs. Its body, `?m <=> [true]`, gives `?m` the value `[true]` |
| 3 | Both goals have run. The fill looks at `?m`. It has a value, so the fill does nothing |

One answer, and the search ends.

If no goal gives a value, the fill lists as today. The query `anyList(?x)` has one goal. It runs,
and gives `?x` no value. Then the fill lists `nil`, `[true]`, `[false]`, …

Today's build runs one rule in the second order already: `rule both(?l: List[Bool]) :- anyList(?l),
isOne(?l)`, where the rule head types the variable. Measured: `both(?l)` answers `[true]`, and the
search ends. Idea 2 is the second order for every variable.

**9. The idea in the user's words (2026-12-22).** "So,  the idea is moving fill up,  in the same
way,  as previous rewrite moved check up?   I.e. rule have no checks and fills for input,  but
instead when logical variable instantiated,  fill is generated at the end of scope?"

Yes. I read "instantiated" as: where the variable is written for the first time, a new variable.
Its scope is the body of the clause that writes it, or the goals of the query.

| | where it stood | where it stands |
|---|---|---|
| the check | in front of the body of the rule that is called | where a typed variable gets a value that nothing proves, in the caller (decisions 7 and 38) |
| the fill | after the body of the rule that is called | after the body of the clause in which the variable is new, or after the goals of the query (idea 2) |

A rule then has no check and no fill for its columns. A typed column says the type, and no more:
the load proves values by it, and knows the type of a new variable by it. A rule still has a fill
for each variable that is new in its own body: the two `?` of `rule pair(?l: List[Bool]) :- ?l <=>
[?, ?]`.

What it changes, read from the idea and not built:

- "The rule", item 1, and §1 of the draft: the listing moves from the column to the clause in
  which the variable is new. The answers of §1's table stay.
- `existsOne()` and `existsNone()` end. Today they do not (measured).
- Over `rule firstBool(?b: Bool) :- anyBool(?b), !`, `firstBool(?b)` answers `true`, `false`. Today
  it answers `true` (measured). `firstPair(?l)` keeps `[true, true]`.

Not worked out: how a program lists before a cut on purpose, a variable first written under `not`,
and a part with no value that an untyped rule wrote (§2.39, point 7).

**10. The question.** Is this the direction: no fill at a rule's columns, and a fill at the end of
the scope where a variable is new? Then the cut and `not` are worked out next, with programs.

*The user:* "So, when we type query,  we add fill at the end of the query.  Ok.  lets try this
way". Decision 40. §2.42 goes on from here.

### 2.42 A new variable that a rule passes up: the fill goes with the variable (the user, 2026-12-22)

Asked, and not answered yet: point 9.

**1. The user's questions, after decision 40.** "I also ask about  'one-layer' and creating new
logical variable and passing it up". And: "I.e.  if rules instantiate logical variable,  it  insert
fill for it at the end of the rule. Can we think about situation, where rule instantiate logical
value with attached fill and pass it up."

**2. The situation.** `docs/measurements/077-review/fill-up.anthill`, the whole file:

```anthill
namespace m
  import anthill.prelude.{List, Bool}

  -- ?e is new in `wrap`. It is a part of the value that `wrap` gives ?l, so the caller gets it.
  rule wrap(?l: List[List[Bool]]) :- ?l <=> [?e]

  -- The caller's next goal gives that part a value. ?l is typed by wrapOne's own rule head.
  rule wrapOne(?l: List[List[Bool]]) :- wrap(?l), ?l <=> [[true]]

  -- The same two goals. ?m is new in the caller.
  rule existsWrapOne() :- wrap(?m), ?m <=> [[true]]
end
```

`wrap` writes the new variable `?e`, and passes it up to its caller inside the value of `?l`.

| goal | answers today (measured) |
|---|---|
| `wrap(?l)` | `[nil]`, `[[true]]`, `[[false]]`, `[[true, true]]`, …, without end |
| `wrapOne(?l)` | `[[true]]`, and the search ends |
| `existsWrapOne()` | `true`, and the search stops at the step limit |

`wrapOne(?l)` ends today in this way: `wrap` does not list, since the rule head of `wrapOne` types
`?l`. The next goal gives `?e` the value `[true]`. `wrapOne`'s fill then walks `[[true]]`, and
finds no part without a value.

**3. A fill at the end of the rule that writes the variable is worse than today here.** That is
how I worded decision 40 in §2.41, point 9: "after the body of the clause in which the variable is
new". `?e` is new in `wrap`. So `wrap` would list `?e` when its body ends, before the caller's
next goal: `[nil]`, `[[true]]`, `[[false]]`, … `wrapOne(?l)` would answer `[[true]]`, and a second
answer would be looked for without end. The walk that finds the part late today is gone
(decision 39), and nothing takes its place.

**4. The user's idea: the fill is attached to the variable, and goes up with it.**
`wrapOne(?l)`, step by step:

| step | what happens |
|---|---|
| 1 | `wrap`'s body gives `?l` the value `[?e]`. `?e` is new and has the type `List[Bool]`: it carries that type's fill. Nothing is listed |
| 2 | `wrap` ends. The caller has `?l` with the value `[?e]`, and `?e` still carries its fill |
| 3 | the caller's next goal, `?l <=> [[true]]`, gives `?e` the value `[true]` |
| 4 | the query ends. No variable is left without a value, so no fill runs |

One answer, `[[true]]`, and the search ends, with no walk. `existsWrapOne()` runs the same four
steps, and ends too.

**5. The rule it gives.** Read from the idea: not built.

> A typed variable carries its fill from the place where it is new. The fill goes with the
> variable: down to a rule that is called, and up to the caller, alone or as a part of a value.
> Nothing is listed while goals are still to run. When the query ends, each variable that still
> has no value is listed by the fill that it carries.

Three notes:

- A variable that gets a value loses nothing: the fill is not a test, and for a variable that has
  a value it does nothing (decision 39).
- When `<=>` joins two variables that carry fills, one variable is left, with one fill. The load
  has held both sides to one type (kernel-language §5.3).
- It closes the open point of §2.39, point 7: a part with no value that an untyped rule wrote.
  The test at the boundary (decision 38) walks that value in any case. Where it meets a part
  with no value, it attaches the fill of the type that the part must have. `ownOpen(?l)` then
  keeps its two answers.

**6. "One layer" is the same thing.** A fill that gives one layer gives a constructor with new
variables for its parts: `cons(?h, ?t)`. The fill has created `?h` and `?t`, and passes them up:
each carries the fill of its own type. So it needs nothing beside the rule of point 5. What it
gives: a goal that waits for a part can refuse a value before the other parts are listed. It gives
no other answers. The order "by size, smallest first" (the draft, §1) has to stay, so that every
value is reached.

**7. What the rule answers, beside today.** Today's answers are measured (the files of
`docs/measurements/077-review/`). The last column is read from the rule.

| goal | today | the fill attached to the variable, run when the query ends |
|---|---|---|
| `wrapOne(?l)` | `[[true]]`, ends | the same, with no walk |
| `existsWrapOne()` | `true`, no end | `true`, ends |
| `existsOne()` | `true`, no end | `true`, ends |
| `existsNone()` | none, no end | none, ends |
| `both(?l)`, `bothNone(?l)` | end | the same |
| `anyList(?x)`, `colour(?x)`, `outer(?x)` | the values of the type | the same: the query's variable is listed when the query ends |
| `twoCells(?l)`, `anyBools([true, ?c])` | four lists; `?c` is `true`, `false` | the same |
| `lenNew(?n)`, `lenHead(?l, ?n)` | `0`, `1`, …; `nil` and `0`, … | the same answers: `List.length` waits for the value |
| `notRed(?c)`, `notRedAfter(?c)` | `green`, `blue` | the same: `not` waits for the value |
| `existsNotRed()`, `existsNotFirst()` | `true` | the same |
| `lenIsOne(?l)` | `[true]`, `[false]`, no end | the same: nothing ends it (§2.41, point 4) |
| `firstWritten(?c)`, the listing written as a goal in front of the cut | `red` | `red` |
| `noRed()`, over `rule noRed() :- not(isRed(?c))` | conditional: `not(isRed(?_))` is left waiting | `true`: `?c` is new in `noRed`, carries its fill, and is listed |
| `firstColour(?c)`, `firstBool(?b)` | the first value | every value, if only the end of the query runs fills (point 8) |
| `firstPair(?l)` | `[true, true]` | four lists, if only the end of the query runs fills (point 8) |

**8. What is to decide next. Not asked here.**

- *A cut.* With "when the query ends" alone, the cut comes before anything is listed, and the last
  two lines of the table change. The other reading: a cut takes the first answer of the goals in
  front of it, as a reader of a query does, so the fills run in front of a cut too. Then
  `firstPair(?l)` keeps `[true, true]` and `firstBool(?b)` keeps `true`, as the amendment of
  2026-12-10 has them.
- *`not`.* The goal under `not` must be decided. So the end of that goal is an end as the end of a
  query is: a variable that was made inside it and has no value is listed there.
- *Not looked at:* how an answer that the search keeps for a goal it has answered before holds a
  variable with its fill.

**9. The question.** Is this the rule: a typed variable carries its fill, the fill goes up with
the variable, and it runs when the query ends?

*The user:* "Up to the caller without scoping will be incorrect.  Are logical variables have
scopes now?" So "it runs when the query ends" is not the rule. §2.43 goes on from here.

### 2.43 A logical variable needs a scope (the user, 2026-12-22)

Asked, and not answered yet: point 7.

**1. The user's objection and question.** To §2.42, point 9: "Up to the caller without scoping will
be incorrect.  Are logical variables have scopes now?" And: "If not, it means each logical value
will go throught all rules,  which is also ineffective".

**2. Do logical variables have scopes today? In the program text, yes. In the search, no.**

- *In the text.* A variable belongs to its clause, or to the query: "`?name` (named, shared within
  scope)". A quantifier's variable belongs to its quantifier.
- *In the search.* When a clause is opened, each of its variables becomes a fresh global variable
  (`Var::Global(VarId)` in `term.rs`: "used during resolution after opening binders … freely
  unifiable with any term"). Nothing records which clause made it. The search does keep scopes,
  for goals: a clause's body, a side of `|`, a quantifier's instances, a discharge
  (`open_scope` in `resolve.rs`). What such a scope holds is its cut and its assumptions
  (`ScopeOpen { pops, cut }`). It holds no variables.

The spec says the same of `not` (kernel-language, "A negated quantifier is decided"): "`not`
delays on a negand that holds an unbound variable, since a caller may yet bind it; a quantifier's
binder is not such a variable".

**3. Two measured signs of it.** `docs/measurements/077-review/fill-local.anthill` (the first two
rules) and `fill-scope.anthill` (the last two):

```anthill
rule anyBool(?b: Bool) :- true
rule anyList(?l: List[Bool]) :- true
rule isRed(?x: Colour) :- ?x <=> red

rule hasBool() :- anyBool(?c)
rule hasList() :- anyList(?m)
rule noRed() :- not(isRed(?c))
```

| goal | answers today | what it shows |
|---|---|---|
| `hasBool()` | `true`, "1 solution(s)", and the search ends | `Bool` has two values |
| `hasList()` | `true`, and the search stops at the step limit | `?m` is listed without end. Only `hasList` can see `?m`, and one list is enough to say that `hasList()` holds |
| `noRed()` | conditional: `not(isRed(?_))` is left waiting | the search waits for a caller to give `?c` a value. No caller can see `?c` |

**4. The user is right on both points.** "It runs when the query ends" (§2.42, point 5) makes
every variable a variable of the query.

- *Incorrect:* a variable that only its own clause can see is then listed at the end of the
  query. `hasList()` would go on without end, as it does today. And a goal under `not`, or the
  goals in front of a cut, would be left with a variable that nobody has decided.
- *Not effective:* every typed variable that a clause makes would be carried through every rule
  above it, up to the query, and looked at there.

**5. What a scope gives.** Read from the idea: not built, and not worked out.

> A typed variable belongs to the clause that writes it. When the body of that clause ends:
>
> - the variable has a value: nothing is done. The variable is finished there;
> - it has no value, and the clause has given it to its caller, alone or as a part of the value
>   of a rule-head variable: it belongs to the caller's clause from then on, by the same rule;
> - it has no value, and only this clause can see it: its fill runs here. One value is enough,
>   since nobody else can see which value it was.
>
> A variable of the query that has no value when the query ends is listed.

So most variables are finished in the clause that makes them. Only a variable with no value that
the clause really passes up goes one scope up.

| goal | today | with scopes |
|---|---|---|
| `wrapOne(?l)` | `[[true]]`, ends | the same. `?e` goes up from `wrap` to `wrapOne`, gets `[true]` there, and nothing is listed |
| `existsWrapOne()`, `existsOne()` | `true`, no end | `true`, ends |
| `hasList()` | `true`, no end | `true`, ends: only `hasList` can see `?m`, and one list is enough |
| `noRed()` | conditional | `true`: only `noRed` can see `?c`, so its fill runs when the body ends. `red` is refused by the goal that waits, and `green` holds |
| `wrap(?l)`, asked as a query | `[nil]`, `[[true]]`, …, without end | the same: `?e` goes up to the query, and the query lists it |

"One value is enough" is a point of its own: it takes away answers that repeat, and no answer
that differs. To be shown and decided with scopes.

**6. The hard part. Not worked out.** How the search knows, when a body ends, that a variable was
given to the caller, without a walk of a value. Two sources:

- *The load.* It sees the goals in which the clause itself writes a new variable into a value of a
  rule-head variable: `?l <=> [?e]` in `wrap`.
- *The search.* A variable can keep the depth of the clause that made it. At the moment a
  variable of an outer clause gets a value, the variables written in that value move to the
  outer clause. Type inference does the same to find which type variables are local to a `let`
  ("levels"). The cost is paid when a value is given, and only for the variables written in the
  goal: no value is walked. Whether that is exact for a variable deep inside a value that was
  given earlier is the question to work out.

A cut and `not` (§2.42, point 8) get their answer from scopes too: the goal under `not`, and the
goals in front of a cut, are scopes with an end.

**7. The question.** Shall scopes for logical variables be worked out next, with programs: when a
variable moves to the caller's clause, and how the search can know it without a walk?

*The user:* "I casn' understand 'the load' , and the search looks incorrect, it should be some
sematics bounds." And: "(like forall give scope)". Both sources of point 6 are taken back, and
so is the second line of point 5's rule, a variable that moves to the caller's clause. §2.44
goes on from here.

### 2.44 The scope of a variable is its clause, as a quantifier gives one (the user, 2026-12-22)

Asked, and not answered yet: point 7.

**1. The user's messages.** To §2.43, point 6: "I casn' understand 'the load' , and the search looks
incorrect, it should be some sematics bounds." Then: "(like forall give scope)". Then: "So, the
whole idea of 060 into translating untyped rules into typed is not implementable?"

**2. Is the idea of 060 not implementable? It is implementable.** 060 has the load rewrite a typed
rule into an untyped one, with goals added. Today's build does that: `outer` is stored with two
goals in front of its body and the fill after it (measured, §2.38), and the whole test suite runs
on rules stored in this way (13 764 passed, 2026-12-21). What was found is a cost, the walk of a
value by the fill. It was no impossibility.

What a rewrite of the text cannot do is the idea of §2.42: a rule that passes its own variable up
to its caller, not listed, with a fill attached. That needs scopes in the search, and the search
has none (§2.43). It is not needed, if the scope is the one of point 3.

**3. "Like forall gives a scope": a clause is such a scope already.** In logic, the rule

```anthill
rule wrap(?l: List[List[Bool]]) :- ?l <=> [?e]
```

reads: for all `l`, `wrap(l)` holds if there exists an `e` with `l = [e]`. A variable of the rule
head is "for all": it is the caller's. A variable that is written only in the body is "exists":
its scope is the body, and it ends where the body ends. This scope is in the text of the program.
The language's written quantifiers give a scope in the same way: the variable of `forall ?p in …`
belongs to its quantifier (kernel-language, "A negated quantifier is decided").

"The load" in §2.43 meant no more than: the step that reads the program and types it, before any
query runs. It knows this scope, since it reads the text.

**4. The rule. It is decision 40, as the user said it.** "if rules instantiate logical variable,
it  insert fill for it at the end of the rule".

> The scope of a typed variable is the clause that writes it. A variable of the rule head is
> written by the caller. A variable that is written only in the body is the clause's own. When
> the body ends, each of the clause's own typed variables that has no value is listed by the fill
> of its type. A query is a scope too: its variables are listed when its goals end.
>
> A rule does not pass its own variable up to its caller without listing it. If the caller is to
> own a variable, the variable is in the rule head.

**5. The rewrite it gives.** In words, since a rewritten rule is no program:

- in front of a goal that gives a typed variable a value which nothing proves: the check (decisions
  7 and 38);
- at the end of the body of a clause: one fill goal for each typed variable that is written only
  in that body. Each looks at its variable alone, and does nothing if the variable has a value
  (decision 39);
- at the end of a query: the same, for the query's variables.

`wrap` gets one such goal, for `?e`. `wrapOne` gets none: it writes no variable of its own. All of
it is decided when the program is read. The search needs to know nothing about scopes.

**6. The user's situation under this rule.** `docs/measurements/077-review/fill-up.anthill` has
the three ways to write it. Today's answers are measured. The last column is read from the rule.

| | how the program writes it | today | the clause is the scope |
|---|---|---|---|
| A | `rule wrapOne(?l: List[List[Bool]]) :- wrap(?l), ?l <=> [[true]]` | `[[true]]`, ends | `wrap` lists its own `?e` when its body ends, before the next goal: `[[true]]`, and a second answer is looked for without end |
| B | `rule wrapOneB(?l: List[List[Bool]]) :- ?l <=> [[true]], wrap(?l)`: the goal that gives the value first | `[[true]]`, ends | ends: in `wrap`, `?l <=> [?e]` gives `?e` the value `[true]`, and nothing is listed |
| C | `rule wrapC(?l: List[List[Bool]], ?e: List[Bool]) :- ?l <=> [?e]` and `rule wrapOneC(?l: List[List[Bool]]) :- wrapC(?l, ?e), ?l <=> [[true]]`: `?e` in the rule head | `[[true]]`, no end: `wrapC` lists the caller's new `?e` | ends: `?e` is `wrapOneC`'s own. `wrapC` lists nothing. `?e` has the value `[true]` when the body of `wrapOneC` ends |

So one way of writing it (A) is worse than today, and one (C) is better. The other programs of
§2.42, point 7, under this rule:

| goal | today | the clause is the scope |
|---|---|---|
| `both(?l)`, `bothNone(?l)` | end | end: no clause there writes a variable of its own |
| `existsOne()`, `existsNone()` | no end | end: `?m` is listed when the body ends, and has a value then |
| `existsWrapOne()` | `true`, no end | the same as today: `wrap` lists its own `?e` |
| `firstPair(?l)` | `[true, true]` | `[true, true]`: `pair` lists its two cells when its body ends, before the cut. No rule for a cut is needed |
| `firstBool(?b)`, `firstColour(?c)` | the first value | every value: the variable is the query's, and nothing is listed before the cut. `firstWritten(?c)`, with the listing written as a goal, answers `red` |
| `noRed()` | conditional | `true`: `?c` is `noRed`'s own, and is listed when the body ends |
| `hasList()` | `true`, no end | the same as today |
| `lenNew(?n)`, `notRed(?c)`, `twoCells(?l)`, `anyBools([true, ?c])` | their answers | the same answers |

Still open, and not asked here: a part with no value that an untyped rule wrote (`ownOpen`, §2.39,
point 7). And, for a variable that the text of its clause ties to no variable of the rule head
(`hasList`, `noRed`), whether one value is enough.

**7. The question.** Is this the rule: the clause is the scope, so a clause lists its own typed
variables when its body ends, and a variable goes up to the caller only as a variable of the rule
head?

*Not answered with a yes or a no.* The user went on from the rule: "So, translation of notRed
will be: rule noRed() :- not(isRed(?c)),SortDomaon[Colour].fill(c)", and "typer will insert fill
at the end of rule where ?y was introduced". §2.45 has both, and the rule run by hand.

### 2.45 The rewrite written by hand and run; what `forall` gives; an untyped rule and `narrow` (2026-12-22)

Asked, and not answered yet: point 6.

**1. The user's messages.** "1.  So, translation of notRed will be: rule noRed() :-
not(isRed(?c)),SortDomaon[Colour].fill(c)   2.  We have forall in resolve enging.  Is it works at
all?   Does it introduce scope?" And: "Untyped rule:   we use narrow(?x,?y),   ?y is types,  so
typer will insert fill at the end of rule where ?y was introduced."

**2. The rewrite of `noRed`: yes, with `?c` in the fill goal.**

```anthill
rule noRed() :- not(isRed(?c)), SortDomain[Colour].fill(?c)
```

Written by hand and run on today's build (`docs/measurements/077-review/fill-byhand.anthill`,
`noRedW()`): `true`, "1 solution(s)", and the search ends. `not` waits for `?c`. The fill gives
`red`, and `not` refuses it. The fill gives `green`, and `not` holds. The typed rule answers
"conditional" today (§2.43, point 3).

**3. The other programs, by hand.** The same file has the rewrite of §2.44 written out: rules with
no written type, and the goal `SortDomain[T].fill(?v)` at the end of the body of the clause that
writes `?v`. A rule whose name begins with `q` stands for the query, and ends with the fill of the
query's variable.

| program | the rewrite, by hand, on today's build | the typed program on today's build |
|---|---|---|
| `noRed()` | `true`, ends | conditional |
| `existsOne()` | `true`, ends | `true`, no end |
| `existsNone()` | no solutions, ends | none, no end |
| `both(?l)` | `[true]`, ends | `[true]`, ends |
| `anyList(?l)`, three answers asked | `nil`, `[true]`, `[false]`, more exist | the same |
| `wrapOne(?l)`, way A | `[[true]]`, no end | `[[true]]`, ends |
| `wrapOne(?l)`, way B | `[[true]]`, ends | `[[true]]`, ends |
| `wrapOne(?l)`, way C | `[[true]]`, ends, with `wrapC`'s one goal written in place of the goal `wrapC(?l, ?e)` | `[[true]]`, no end |

Each line agrees with what §2.44 read from the rule.

*One thing about way C.* With `wrapCW(?l, ?e)` kept as a goal, the hand-written form does not end.
Today's build gives a column with no written type a type of its own, and stores `wrapCW` with a
check and a fill at that type (`fill-byhand-today.txt`, "stored: wrapCW"). That fill lists `?e`.
So a rule with no written type is not untyped today. The rewrite takes this away (decision 8: an
untyped rule's column has no type).

**4. `forall` today: it works, and it gives its variable a scope at load only.**
`docs/measurements/077-review/forall.anthill`:

```anthill
rule isRed(?x: Colour) :- ?x <=> red
rule allRed(?l: List[Colour]) :- (forall ?x in ?l: isRed(?x))
rule someRed(?l: List[Colour]) :- (some ?x in ?l: isRed(?x))
```

| goal | answers today |
|---|---|
| `allRed([red, red])` | `true` |
| `allRed([red, green])` | no solutions |
| `allRed(nil)` | `true` |
| `someRed([green, red])` | `true` |
| `someRed([green, blue])` | no solutions |
| `allRed(?l)`, four answers asked | `nil`, `[red]`, `[red, red]`, `[red, red, red]`, more exist |

What the spec says of its scope (kernel-language, "Bounded quantification over a collection"):

- "The binder `?x` is bound to each concrete element in turn; any other variables in the body are
  ordinary rule variables, shared with the surrounding clause".
- "The binder is **not** separately scoped — it shares the enclosing clause's variable space — so
  it must be a **fresh** name, used only inside its quantifier". A binder that the clause writes
  outside its quantifier too is refused at load. Measured, `forall-leak.anthill`: "`?x` is the
  binder of the quantifier at 11:46 and is written here, outside it".
- "Whether a binder should instead **shadow** … is an open question (WI-20261121-9WMZ1)."
- A second form, `(forall(?x), A -: C)`, makes a fresh fixed variable for `?x` and proves `C` under
  `A`. Its binder is held to the same rule.

In the search, each element of the list opens the body as a scope of goals. No variable is tied
to that scope (§2.43, point 2). So `forall` gives its variable a scope in the same way as the
clause does in §2.44: the scope is read from the text, and the load holds the program to it.

**5. An untyped rule and `narrow`: the user's sentence holds.** In `narrow[A](?x, ?y)` the clause
that writes the goal writes `?y`, a new variable of type `A`. So that clause ends with the fill of
`?y`. If the untyped rule gave `?x` no value, `?y` has none when the body ends, and it is listed
there.

**6. The one case that is left: a value with a part that has no value.**
`docs/measurements/077-review/fill-nowalk.anthill`:

```anthill
rule srcOpen(?r) :- ?r <=> [true, ?]              -- an untyped rule: the second element has no value
rule ownOpen(?l: List[Bool]) :- srcOpen(?l)       -- a typed rule head over it
```

The list that `srcOpen` gives has two elements. The first is `true`. The second is written `?`:
a variable with no name, and it has no value. ("Cell" was my word for an element; the user:
"what is cell?". It is no term of Anthill, and this point does not use it now.)

Today `ownOpen(?l)` answers `[true, true]` and `[true, false]` (measured): the fill of `?l` goes
into the list and lists the second element. After decisions 39 and 40 no fill does that: `?l`
has a value, and no typed clause wrote the second element. What is decided: the value is tested
before `?l` gets it (decision 38), and the test walks the list. It finds `true`, and then the
element with no value. Two ways from there:

| | what the test does with an element that has no value | `ownOpen(?l)` answers |
|---|---|---|
| 1 | The element becomes a variable of the clause where the test stands, as if that clause had written it. It is tested if a later goal gives it a value. If it has none when the body ends, it is listed there, as the clause's own variables are | `[true, true]`, `[true, false]`, as today |
| 2 | The test waits for the element, and nothing lists it. That is the draft's sentence now: "it is tested when it is there" | `[true, ?]`, once, with the test left waiting: a conditional answer |

The same holds for a field of an entity that has no value.

The same holds through `narrow`: its body is where the test stands. So through `narrow` the
element is listed when `narrow` ends, before the next goal of the clause that wrote `narrow`.

Recommended: way 1. Every variable with no value inside a typed value then has one clause or
query that lists it: the one that wrote it (§2.46, point 4), or, for a value that an untyped
rule gave, the one where the test stands. The walk is the test's own, so no new walk is added.

**The question.** Shall an element with no value that a test meets become a variable of the
clause where the test stands (way 1), so that `ownOpen(?l)` keeps its two answers?

*(Answered "ok, here agree with 1", and taken back the same day: point 7.)*

**7. The answer, taken back; what "becomes a variable" means (2026-12-22).** The user, to the
question of point 6: "ok, here agree with 1". Then: "but what means 'become a variable'?", "I
can't understans.  Sorry", "I answered by mistake", "Actually - I can't understand mechanism of
'become a variable'". So the answer is taken back, and nothing is decided.

*What the words meant.* The second element of `[true, ?]` is a variable already. The untyped rule
`srcOpen` created it, and it has no type. So no clause has a fill for it. The test in `ownOpen` is
where it gets a type: `Bool`, as an element of a `List[Bool]`. The user's rule (decision 40): a
fill is generated at the end of the scope where a typed variable is introduced. Way 1 says that
this variable is introduced, as a typed one, in `ownOpen`. So its fill is at the end of `ownOpen`,
as for a variable that `ownOpen` writes itself. "Becomes a variable" was a bad way to say it.

*Both ways, written by hand and run on today's build.*
`docs/measurements/077-review/open-part.anthill`, answers in `open-part-today.txt`:

```anthill
namespace m
  import anthill.prelude.{List, Bool}
  import anthill.reflect.{SortDomain}

  rule srcOpenU(?r) :- ?r <=> [true, ?]
  rule ownOpenNoFill(?l) :- srcOpenU(?l), ?l <=> [?a, ?b]
  rule ownOpenW(?l) :- srcOpenU(?l), ?l <=> [?a, ?b], SortDomain[Bool].fill(?a), SortDomain[Bool].fill(?b)
  rule ownOpenThenW(?l) :- srcOpenU(?l), ?l <=> [?a, ?b], ?b <=> false, SortDomain[Bool].fill(?a), SortDomain[Bool].fill(?b)
end
```

| goal | answer today | what it shows |
|---|---|---|
| `ownOpenNoFill(?l)` | `[true, ?]`, conditional: the test waits for the second element | way 2 |
| `ownOpenW(?l)` | `[true, true]`, `[true, false]` | way 1 |
| `ownOpenThenW(?l)` | `[true, false]` | way 1, when a goal in between gives the value: the fill at the end does nothing |

The stored clauses (same file of answers) show that the two written fills are the only goals that
list: today's build adds a test of `?l` to each rule, and no fill.

*The mechanism of way 1.* In `ownOpenW` the two elements have names, `?a` and `?b`: the writer
knows that the list has two elements. The load does not know what an untyped rule will give. So
in way 1 the test does it when it runs:

| step in `ownOpen(?l)` | what it does |
|---|---|
| 1. `srcOpen` runs | gives `[true, ?]` |
| 2. the test at `List[Bool]`, before `?l` gets the list | `true` is a `Bool`. The second element has no value, so there is nothing to test. The test gives it back in a list: the variables that it met with no value, each with its type |
| 3. `?l` gets the list | |
| 4. the last goal of the body | runs the fill of its type on each variable of that list: the second element gets `true`, then `false` |

The one new thing is an output of the test goal. The last goal of the same clause uses it.
Nothing goes to the caller, and the search gets nothing new. Way 2 has no step 4, and step 2
gives nothing back.

Steps 2 and 4 are not built, and not run. The run shows the answers, and that a fill at the end
of the body lists the element. It does not show the test giving the list back: today's language
has no goal that asks whether a variable has no value now.

*Listing at the test itself* (step 2 gives the element its values at once) needs nothing new. It
is the order that decision 40 moved away from: the element is listed before the later goals of
the clause run.

**8. Written, and compiled by hand, side by side.** The user: "Can you put near -- what written
and compiler by-hand ?" Three files in `docs/measurements/077-review/`, with the same two rule
names in each. Their answers are in `own-today.txt`.

*Written by the programmer* (`own-written.anthill`):

```anthill
rule srcOpen(?r) :- ?r <=> [true, ?]
rule ownOpen(?l: List[Bool]) :- srcOpen(?l)
```

*As the load would store it under way 2, written by hand* (`own-way2.anthill`). `srcOpen` is not
changed.

```anthill
rule srcOpen(?r) :- ?r <=> [true, ?]
rule ownOpen(?l) :- srcOpen(?v), SortDomain[List[Bool]].check(?v), ?l <=> ?v
```

*As the load would store it under way 1, written by hand* (`own-way1.anthill`):

```anthill
rule srcOpen(?r) :- ?r <=> [true, ?]
rule ownOpen(?l) :- srcOpen(?v), SortDomain[List[Bool]].check(?v), ?l <=> ?v,
                    ?v <=> [?a, ?b], SortDomain[Bool].fill(?a), SortDomain[Bool].fill(?b)
```

| goal in the compiled text | why it is there |
|---|---|
| `srcOpen(?v)` | the untyped rule gives its value to `?v`, a variable with no type |
| `SortDomain[List[Bool]].check(?v)` | the test: the value came from an untyped rule (decision 38) |
| `?l <=> ?v` | the typed `?l` gets the value after the test |
| `?v <=> [?a, ?b]`, and the two fills | way 1 only: each element is listed at the end of the body, if it has no value then |

Measured on today's build:

| text | `ownOpen(?l)` | `ownOpen([true, false])` |
|---|---|---|
| written (today's build compiles it its own way) | `[true, true]`, `[true, false]` | `true` |
| compiled by hand, way 2 | `[true, ?]`, conditional: the test waits for the second element | `true` |
| compiled by hand, way 1 | `[true, true]`, `[true, false]` | `true` |

One goal of the way 1 text is the hand's, and the load cannot write it: `?v <=> [?a, ?b]`. The
hand knows that the list has two elements. The load does not. In its place the test gives back
the variables that it met with no value, and one goal at the end lists each (point 7). That part
is not built.

What today's build stores for the written program (`own-today.txt`, "stored"): the test of `?l`
in front, the goal `srcOpen(?l)`, and after it a fill of `?l` that walks the list. Way 1 has the
same answers, and no fill walks. Today's build also puts a test of `?l` in front of each by-hand
rule, since it gives a column with no written type a type; it adds no fill to them.

*(Asked after points 7 and 8 in these words: "Shall the test give the variables that it meets
with no value to the last goal of its clause, which lists them (way 1)?" Not answered: point 9.)*

**9. How way 1 can be implemented: one goal that the build has today.** The user: "sorry, what is
way 1 and way 2?" and "I can't. understand way 1 -- how ot can be implemented ?"

*The two ways, once more.* An untyped rule gives a list whose second element has no value. Way 1:
`ownOpen` lists that element at the end of its body. Way 2: nobody lists it.

*The implementation of way 1.* At the end of `ownOpen`'s body the load writes the fill of the list
type, as it works today. That goal goes through the list, element by element. An element that
has a value gets nothing. An element with no value gets each value of its type.

By hand: `docs/measurements/077-review/own-way1-walk.anthill`, answers in
`own-way1-walk-today.txt`. Every goal of it is one that the load can write.

```anthill
rule srcOpen(?r) :- ?r <=> [true, ?]
rule ownOpen(?l) :- srcOpen(?v), SortDomain[List[Bool]].check(?v), ?l <=> ?v, SortDomain[List[Bool]].fill(?v)
```

| goal | answer today |
|---|---|
| `ownOpen(?l)` | `[true, true]`, `[true, false]` |
| `ownOpen3(?l)`, the same text over `rule srcOpen3(?r) :- ?r <=> [?, true, ?]` | four lists: `[true, true, true]`, `[false, true, true]`, `[true, true, false]`, `[false, true, false]` |
| `ownOpenThen(?l)`, with the goal `?l <=> [?, false]` in front of the last goal | `[true, false]` |
| `ownOpen([true, false])` | `true` |

Way 2 is the same text without the last goal (`own-way2.anthill`, point 8): `[true, ?]`,
conditional.

What the last goal does with `[true, ?]`:

| step | it looks at | what it does |
|---|---|---|
| 1 | the list | it is not empty: the first element, and the rest |
| 2 | the first element, `true` | it has a value, a `Bool`: nothing to give |
| 3 | the rest, `[?]` | it is not empty: the first element, and the rest |
| 4 | the element `?` | it has no value: it gets `true`, and for the next answer `false` |
| 5 | the rest, `nil` | it is empty: done |

The load derives this goal from the type: one clause for each constructor of `List`, `nil` and
`cons`. It is built. Today's build stores it after the body of every typed rule (point 8: what
today's build stores for the written program).

*This takes the place of the way 1 text of points 7 and 8.* The goal `?v <=> [?a, ?b]`, which only
the hand can write, and "the test gives back a list of the variables that it met", which today's
language cannot say, are not needed. They would save the second walk of the value. That is a
matter of the build, and no part of the rule.

*What it costs, and decision 39.* The goal goes through the whole value. It is the walk that
decision 39 takes out of the fill of a typed variable. Way 1 keeps the walk in one place: at the
end of a clause that got a value from an untyped rule. The test goes through the same value in
that clause. Inside typed code no fill walks: every variable with no value is written there by a
clause or a query, which lists it by that variable's own fill (§2.46, point 4).

**10. Way 1 in the general case, in words.** The user: "Sorry,  the question was is not write
this conrete test,  but how in general case way 1 can be implemented.  Can you tell me this,
without running programs." Nothing was run for this point. It is read from how the build works
today, and from the decided rules.

*In one sentence.* At the end of every clause that takes a value from untyped code into a typed
variable, the load adds one goal: the fill of that variable's type, in the form that the build
has today, which goes through a value. The search needs nothing new.

*Step by step, for any clause and any type `T`.*

1. **The load finds the places.** While it types a clause, it finds each goal where a typed
   variable `?x: T` gets a value from untyped code: `?x` is passed to an untyped rule, or `?x` is
   joined by `<=>` with a value that has no proof. This is known from the text and the types,
   before any query runs.
2. **It rewrites that goal.** The goal gets a new variable `?v`, with no type, in place of `?x`.
   After the goal come the test `SortDomain[T].check(?v)`, and then `?x <=> ?v`. This step is the
   same in way 2 (decision 38).
3. **Way 1 adds one goal at the end of that clause's body:** `SortDomain[T].fill(?v)`, in today's
   form. It stands at the end of the clause that has the goal of step 1, and not at the end of
   that clause's caller.
4. **Where that goal comes from.** The load derives it from the declaration of `T`, as it does
   today: one clause for each constructor, and in it the same goal for each field, at the field's
   type. For `List[A]` the goal for the elements comes from the provider of `A`. A `SortDomain`
   that the program wrote gives its own `fill`. Where `T` is a type parameter of the rule, the
   provider comes with the call, as today.
5. **What it does when it runs.** It goes through the value. At a part that has a value, only the
   clause of that part's constructor applies: the goal goes on into the fields and gives no new
   answer. At a part with no value, every clause applies: one answer for each value of the part's
   type, and for a type with values without end, in rounds by size, as today. A type whose fill
   lists nothing leaves the part as it does any variable of that type.

*One derived goal, written in two forms.* The fill of decision 39 is this same goal behind one
question: "has the variable a value? then do nothing". For a variable that a typed clause writes,
the load writes the form with that question, at the end of the scope that owns the variable
(decision 40). At step 3 it writes the form without the question.

*What changes against today.* Today the load writes the test and this fill at every typed rule.
In the rewrite it writes the test at the places of step 1 only, and, in way 1, this fill at the
end of those clauses only. Typed code that calls typed code gets no test and no walk.

*The cost.* One more walk of each value that comes from untyped code. The test is the first walk
of it. The walks do not add up along a chain of typed calls.

*Through `narrow`.* The library rule `rule narrow[A](?x, ?y: A) :- ?y <=> ?x` has such a goal in
its own body. So its clause ends with the goal of step 3, and a part with no value is listed when
`narrow` ends.

**The question.** Shall a clause that gets a value from an untyped rule end with a goal that goes
through that value and lists each element that has no value (way 1)?

*(Answered: way 1. Point 11, and decision 41.)*

**11. The user's answer: way 1, and the walk (2026-12-22).** The user asked first how `[?a, ?b]`
comes into the text of way 1: "how [?a, ?b]  appear here? Get from srcOpen?" It comes from the
hand that wrote `own-way1.anthill`, and the load cannot write it (point 9). Then, to the question
of point 9: "way1 - but it works now only because fill do deep-walk. (which we want to
eliminate)". That is decision 41.

The user is right. The goal of point 9 is today's fill, and it lists the element only because it
goes through the value. Decision 39 takes that walk out of the fill.

*How way 1 is built with no fill that walks.* One walk is left at that place by decision 38: the
check. So the check does the work.

| what the check meets, as it goes through the value | today | in way 1 |
|---|---|---|
| a part that has a value | tests it | the same |
| a part with no value | leaves a waiting test for it, and goes on | the same, and it writes the part down in a list, with the part's type |

At the end of the clause one goal goes through that list, and not through the value. It runs the
fill of decision 39 on each part that is written down: a part that still has no value gets its
values, and a part that a later goal gave a value gets nothing.

The stored text would be:

```anthill
rule ownOpen(?l) :- srcOpen(?v), SortDomain[List[Bool]].check(?v, ?open), ?l <=> ?v, fillEach(?open)
```

`check` with a second column and `fillEach` do not exist today, so this text is not run. For
`[true, ?]`, `?open` holds one entry: the second element, with its type `Bool`. In
`own-way1.anthill` the hand wrote the elements down itself, as `?v <=> [?a, ?b]`; here the check
writes them down when it runs.

| | walks of a value that came from untyped code | a fill that walks |
|---|---|---|
| A. the check writes down the parts with no value, and the goal at the end lists those | one: the check's | none, anywhere |
| B. today's fill is kept at the end of such a clause (point 9) | two | in this one place |

A is what "which we want to eliminate" asks for. The check is an internal goal of the build
already (`apply_check` in the stored clauses of point 8), so its second column is a change inside
the build, and the language gets nothing new. The proposal says only what a program sees: a part
with no value is listed when the body of the clause ends.

*The user, while this point was being written:* "Maybe we should change check -- but this will
be adding dynamically the fills for the checks variables." That is A. The "but" is right: which
parts are in the list is known only when the check runs. It cannot be known earlier, since the
value comes from untyped code. What the load fixes, when it reads the program: the two goals, and
where they stand in the clause. No goal is made while the program runs. The check gives a list,
which is a value, and `fillEach` is an ordinary rule over a list. B finds the same parts when it
runs, by its second walk. Only way 2 finds nothing when the program runs, and its answer keeps a
part with no value.

**12. `push_and` and `push_choice`: at which level they add a goal (2026-12-22).** The user: "We
have kernel-rules push_and and push_or,  it add goal on the top-level or to the current level ?
Hmm, for us current-level is too low (it will be check),   top-level is too hight (it will be
top-level clause)."

Read in `stdlib/anthill/kernel/kernel.anthill` and in the engine's step for them
(`rustland/anthill-core/src/kb/resolve.rs`); nothing was run. The kernel's two goals are
`push_and` and `push_choice` (the user's "push_or"). Both act at the current level: each puts its
goals in the place where it stands, in front of the goals that follow it.

| kernel goal | its comment in `kernel.anthill` | where the goals go |
|---|---|---|
| `push_and(?a, ?b)` | "splices BOTH goals into the current queue ahead of the tail — [?a, ?b, ...tail] — in one frame" | in its own place: `?a`, then `?b`, then the goals that follow |
| `push_choice(?a, ?b)` | "Splits the current goal queue into two branches that share the frame's tail: [?a, ...tail] tried first, [?b, ...tail] on backtrack" | in its own place, as two branches |

So the user's reading holds. The three levels:

| level | what adds a goal there today | for the fill of a part that the check met |
|---|---|---|
| the current place | `push_and`, `push_choice` | too low: inside the check, so the part is listed at once, before the later goals of the clause |
| the query | a goal that waits and never runs: the answer names it as a goal still waiting (§2.43, point 3: `noRed()` answers conditional, with `not(isRed(?_))` waiting) | too high: no rule lists it; the answer is conditional |
| the body of the clause where the check stands | nothing at run time | the level that way 1 needs |

No kernel goal adds a goal at the end of an enclosing clause. One that did would have to know
which enclosing clause is meant: the check is itself made of clauses, nested as deep as the value
is. That would be a mechanism in the search (§2.43, the user: "it should be some sematics
bounds").

A needs no such goal. The check pushes nothing: it gives the parts out as a value, the list in
its second column. The load writes the goal that uses the list in the text of the clause, at its
end. So the level is given by the text of the program, and only the list is found when the
program runs.

**The question.** Is A the way to build way 1: the check writes down the parts that have no
value, and the goal at the end of the clause lists only those?

*(Not answered with a yes or a no. The user went on from A: point 13.)*

**13. The collection for the parts, and `narrow` (2026-12-22).** The user: "fillEach receive a
list of values --- one questions. (Is list is ok collection for this,  maybe better have some
backing by SmallVec),    How narrow with open will changed -- second question." Nothing was run
for this point.

*The collection.* For the meaning any collection will do: `fillEach` goes through the entries
once, and their order does not matter. An entry is a variable with no value, and the provider of
its type. Both goals are internal goals of the build, as `apply_check` and `apply_domain` are
today. So no program sees the collection, and it need not be an Anthill `List`.

| | an Anthill `List` | a small vector that the engine keeps (the user's SmallVec) |
|---|---|---|
| no part with no value, the usual case | `nil` | empty, and nothing is allocated |
| an entry | a `cons` and a pair, built as terms | one slot |
| backtracking | undone with the bindings; nothing to do | the engine has to undo it, or to freeze it when the check ends |
| new in the engine | nothing | a value that holds the vector |

The small vector is the better one in the end, on one condition: backtracking undoes it. Whether
a value of the engine can hold one is to be read when it is built.

*The user, while this point was being written:* "Ok,  optimization we can do later." So the
collection is an Anthill `List` first, and the small vector is a later change inside the build.
It is no part of the proposal.

*What an entry is.* The user: "forEach will receive set of typed values ?    So open should be
not variables,  but pairs (var, domain)". Yes. An entry is a pair: the variable, and the domain
of its type, which is the `SortDomain` provider that the check had in hand at that part. For
`[true, ?]` tested at `List[Bool]`, `?open` holds one pair: the second element, and the domain
of `Bool`. `fillEach` runs, for each pair, the fill of that domain on that variable. The stored
clauses have that goal today, as `apply_domain(domain, variable)` (point 8); here it is in the
form of decision 39, which does nothing for a variable that has a value.

*`narrow`.* Written (decision 31): `rule narrow[A](?x, ?y: A) :- ?y <=> ?x`. Its body is a place
where a typed variable gets a value from untyped code. Two ways to store it.

N1, as any such clause, which is decision 41 read word for word:

```anthill
rule narrow[A](?x, ?y) :- SortDomain[A].check(?x, ?open), ?y <=> ?x, fillEach(?open)
```

The parts are listed when `narrow` ends, before the next goal of the clause that wrote `narrow`.
That is the level that the user called too low (point 12).

N2, `narrow` gives the list out, and the clause that wrote the `narrow` goal lists:

```anthill
rule narrow[A](?x, ?y, ?open) :- SortDomain[A].check(?x, ?open), ?y <=> ?x
-- written:  rule useN(?l: List[Bool]) :- srcOpen(?r), narrow[List[Bool]](?r, ?l), ?l <=> [?, false]
-- stored:
rule useN(?l) :- srcOpen(?r), narrow[List[Bool]](?r, ?l, ?open), ?l <=> [?, false], fillEach(?open)
```

The load adds the third column, as it adds the provider's column today. The program writes
`narrow[A](?x, ?y)`, as before.

| | what happens in `useN(?l)`, over `rule srcOpen(?r) :- ?r <=> [true, ?]` | answer |
|---|---|---|
| N1 | `narrow` lists the second element: `true`, then `false`. The next goal keeps `false` | `[true, false]` |
| N2 | the next goal gives the second element `false`. At the end nothing is left to list | `[true, false]` |

The answers are the same here. They differ where the part's type has values without end: under N1
the first answer comes, and a reader that asks for a second one waits without end, as in
`wrapOne`, way A (§2.47, point 4). Under N2 the search ends.

*When `?x` has no value at all.* Nothing is written down, in N1 and in N2. After `?y <=> ?x` the
two are one variable. `?y` is listed by its own fill, at the end of the scope that owns it. The
user (point 1): "typer will insert fill at the end of rule where ?y was introduced".

Recommended: N2. A part is then listed at the end of the clause that wrote the crossing, for a
`narrow` goal as for a typed variable that is passed to an untyped rule. Its cost: the load knows
`narrow`, to add the column.

**The question.** Shall `narrow` give the list out, so that the clause that wrote the `narrow`
goal lists the parts at its end (N2)?

**14. Is the third column hidden from the user? (2026-12-22)** The user: "I'm not sure, that we
should  hide. $open in narrow for user...    it means it will be hard to debug,  and looks like
we will have two 'dialects' of untyped rules...   from other things - narrow already typed,  so
we can say that narrow transform is part of typing and we have untyped-narrow with 3 arguments."
Nothing was run for this point; the listing it names was run for point 8.

The user's second reading holds, and it answers both worries.

*Two levels, and one language that programs write.* A program writes rules, typed or untyped,
and it writes `narrow[A](?x, ?y)` with two arguments. The load types every clause, and stores it
as an untyped clause. `narrow` is a typed rule. So its stored form comes from typing, as the
stored form of every typed rule does: an untyped rule with three arguments. No program writes a
stored form. So there is one language to write in, and no second dialect of it.

*The third column can be seen.* The stored clauses can be listed today, with
`anthill query --mode functor <name>`. They already have goals and variables that the program
did not write. Over `rule ownOpen(?l: List[Bool]) :- srcOpen(?l)` the listing shows
`apply_check(?#1, ?#0, …)`, `apply_domain(?#1, ?#0, …)` and
`find_dictionary(SortDomain, SortDomain, ?#0, out: ?#1)` (`own-today.txt`, "stored"). The third
column of `narrow` and the goal `fillEach` would be in that listing in the same way.

So the user does not write `?open`, and it is not hidden from the user.

**The question.** Shall it be so: typing stores `narrow` as an untyped rule with three arguments,
and the clause that wrote the `narrow` goal ends with `fillEach` (N2)?

*(Not answered: the user asked for variants. Point 15.)*

**15. Variants in this direction (2026-12-22).** The user: "let explore variants in this
direction". Nothing here is run. No variant can be written by hand today: `check` has one column.

One program for all three:

```anthill
rule srcOpen(?r) :- ?r <=> [true, ?]
rule useN(?l: List[Bool]) :- srcOpen(?r), narrow[List[Bool]](?r, ?l), ?l <=> [?, false]
```

**V1. Typing stores `narrow` with three columns.** It is the user's "untyped-narrow with 3
arguments", and N2 of point 13. The program is as above. Stored:

```anthill
rule narrow[A](?x, ?y, ?open) :- SortDomain[A].check(?x, ?open), ?y <=> ?x
rule useN(?l) :- srcOpen(?r), narrow[List[Bool]](?r, ?l, ?open), ?l <=> [?, false], fillEach(?open)
```

**V2. The program writes the third argument.** `narrow` has three columns in the language, and
`fillEach` is a rule of the library. Typing adds nothing for them. The program is:

```anthill
rule useN(?l: List[Bool]) :- srcOpen(?r), narrow[List[Bool]](?r, ?l, ?open), ?l <=> [?, false], fillEach(?open)
```

A program that leaves `fillEach(?open)` out gets way 2 for that goal: the parts stay with no
value. So way 1 or way 2 is the program's choice, goal by goal.

**V3. Typing expands a `narrow` goal in the clause that writes it.** The program is as above.
There is no stored rule `narrow`, and no third column. Stored:

```anthill
rule useN(?l) :- srcOpen(?r), SortDomain[List[Bool]].check(?r, ?open), ?l <=> ?r, ?l <=> [?, false], fillEach(?open)
```

These are the goals that typing writes where a typed variable is passed to an untyped rule
(`ownOpen`, point 11). So the two ways to cross have one stored shape.

| | V1 | V2 | V3 |
|---|---|---|---|
| the program writes | `narrow[A](?x, ?y)` | `narrow[A](?x, ?y, ?open)`, and `fillEach(?open)` | `narrow[A](?x, ?y)` |
| a column that the user did not write | one, on `narrow` | none | none: there is no such column |
| goals that the user did not write | `fillEach`, in the caller | none | the check, the join and `fillEach`, in the caller |
| where to look when debugging | the listing of `narrow`, and of the caller | the program's own text | the listing of the caller alone |
| what changes in the language: what typing does at a `narrow` goal | it adds a column to `narrow`, and a goal to the caller | nothing | it puts other goals in the place of the `narrow` goal, and adds one at the end of the caller |
| typing knows the name `narrow` | yes | no | yes |
| new in the library | nothing | a rule with three columns, the rule `fillEach`, a type for the list | nothing |
| what a program writes more than today | nothing | the third argument, and the `fillEach` goal | nothing |
| a program can leave the listing out | no | yes | no |

*(The table is corrected, 2026-12-22. It had one line, "new in the language", that gave V2 "the
third column, `fillEach`, a type for the list" and gave V1 and V3 "nothing". The user: "I can't
understand,  why you write, that V2 variant changes in the language most, when it changes
less?" The user is right. That line counted what a program writes more than today, under the
wrong heading. A rule, a rule and a type are items of the library, written in the language as
it is. V1 and V3 are the ones that change the language: typing does something new at a
`narrow` goal, and knows that name.)*

*Not offered:* a column of this kind on every typed rule, so that each rule gives its list to its
caller. That is the passing up through all rules, which the user ruled out (§2.42, point 9).

*In V1 and V3, `narrow` passed as a value* (a rule given to another rule) cannot be expanded, and
has no caller's clause to list in. Either the load refuses it, or it lists at its own end (N1).

Recommended: V3. The user's worry was a column hidden in `narrow`; in V3 there is none. The
listing of one clause shows everything that runs for it. And it is the user's own sentence,
"narrow transform is part of typing", taken one step further: the transform is done in the clause
that wrote the goal. Decision 31 stands: `rule narrow[A](?x, ?y: A) :- ?y <=> ?x` says what the
goal means and how it is typed.

**The question.** Which shall it be: V3 (typing expands a `narrow` goal in the clause that writes
it), V1 (typing stores `narrow` with three columns), or V2 (the program writes the third
argument)?

*(Not answered: the user named what V3 cannot do. Point 16.)*

**16. `narrow` passed to a higher-order predicate (2026-12-22).** The user: "But it means, that
we can't  pass expression with narrow in a hight-level predicate". Nothing was run for this
point. What a program can pass is read in proposal 077 (its record of 2026-11-27, measured then):
a rule's name is a value, and a rule that gets it applies it. With
`rule apply1(?p, ?x) :- ?p(?x)`, the goal `apply1(colours, ?x)` answers `red`, `green`, `blue`:
the rule runs in place.

The user is right. Over `rule apply2(?p, ?x, ?y) :- ?p(?x, ?y)` and the goal
`apply2(narrow[Bool], ?u, ?t)`:

| | what `?p(?x, ?y)` finds |
|---|---|
| V3 | no stored rule `narrow`: there is nothing to run |
| V1 | a stored rule with three columns, applied to two arguments |
| V2 | a rule with three columns, applied to two arguments. The program has to pass a rule of its own with two columns, written over `narrow` |
| N1 (point 13) | the ordinary rule with two columns: it runs in place |

So only a `narrow` that is an ordinary rule with two columns can be passed. That is N1:

```anthill
-- written (decision 31)
rule narrow[A](?x, ?y: A) :- ?y <=> ?x
-- stored
rule narrow[A](?x, ?y) :- SortDomain[A].check(?x, ?open), ?y <=> ?x, fillEach(?open)
```

`?open` is a variable of `narrow`'s own stored clause, as it is in `ownOpen`'s (point 11). No
column is added. Typing does not know the name `narrow`: its clause is stored as any clause in
which a typed variable gets a value from untyped code (decision 41). The listing of `narrow`
shows all of it.

*Its cost.* A part with no value, inside the value, is listed when `narrow` ends: before the next
goal of the clause that wrote the `narrow` goal. For that reason N2 and then V3 were recommended.
What a program can do about it:

- give the part its value on the untyped side, in front of the `narrow` goal:
  `srcOpen(?r), ?r <=> [?, false], narrow[List[Bool]](?r, ?l)`;
- or pass a typed variable of its rule head to the untyped rule, with no `narrow`. Then the part
  is listed at the end of that clause (`ownOpen`, decision 41).

When `?x` has no value at all, nothing is listed in `narrow` (point 13): `?y` has its own fill at
the end of the scope that owns it.

*The recommendation of V3 is taken back.* It cannot meet this use.

*A mix is possible, and not recommended:* V3 for a `narrow` goal, and N1 for `narrow` passed by
name. One name would then list its parts at two different places.

**The question.** Shall `narrow` stay an ordinary rule with two columns, whose own stored clause
ends with `fillEach` (N1)?

*(Not answered as asked: while point 16 was being written the user chose V2. Point 17.)*

**17. The user's choice: V2 (2026-12-22).** The user: "I think we should have V2 as variant which
is easy to debug and change nothing in language." That is decision 42. Nothing was run for this
point.

*What it means.*

- The rule that takes a value from untyped code into a typed variable has a column for the list
  of the parts with no value. The program writes that column.
- `fillEach` is a rule of the library. The program calls it where the parts are to be listed.
- Typing adds no column and no goal for them at such a goal. What runs is what the program wrote.
- A program that does not call `fillEach` leaves the parts with no value for that goal (way 2
  there). So the choice is the program's, goal by goal.

*A correction of point 15's table.* Its line "new in the language" said for V2: "the third
column, `fillEach`, a type for the list". The user is right that the language does not change:
these are a rule, a rule and a type of the library. No syntax is added, and typing does nothing
new at the goal.

*What the build has to give for it* (not built): a check that gives the list out, for every type,
derived as `check` and `fill` are today; and an entry of the list that `fillEach` can run, the
variable and its domain (point 13).

*Passing to a higher-order predicate* (point 16) holds for V2: the rule is an ordinary rule of the
library, and a rule that gets it applies it with the arguments it has.

*What it changes: decision 31.* Decision 31 has `rule narrow[A](?x, ?y: A) :- ?y <=> ?x`, with two
columns. Two ways from here:

a. `narrow` gets the third column, and there is no two-argument rule.

```anthill
rule useN(?l: List[Bool]) :- srcOpen(?r), narrow[List[Bool]](?r, ?l, ?open), ?l <=> [?, false], fillEach(?open)
```

b. `narrow` stays as decision 31 has it, and the library writes it over a new rule with three
columns, here named `narrowOpen`:

```anthill
-- library
rule narrow[A](?x, ?y: A) :- narrowOpen[A](?x, ?y, ?open), fillEach(?open)
-- a program that does not care where the parts are listed
rule useN(?l: List[Bool]) :- srcOpen(?r), narrow[List[Bool]](?r, ?l), ?l <=> [?, false]
-- a program that lists them at the end of its own clause
rule useN(?l: List[Bool]) :- srcOpen(?r), narrowOpen[List[Bool]](?r, ?l, ?open), ?l <=> [?, false], fillEach(?open)
```

| | a | b |
|---|---|---|
| the text of the draft and its examples that write `narrow[A](?x, ?y)` | each gets a third argument and a `fillEach` goal | stay as they are |
| a program that does not care | writes `?open` and `fillEach` at every `narrow` | writes `narrow` |
| what `narrow[A](?x, ?y)` does with a part that has no value | there is no such goal | lists it when `narrow` ends; its two goals are in the library's text |
| a higher-order predicate that applies two arguments | the program writes a two-argument rule of its own | takes `narrow` |

Recommended: b. Nothing is hidden in it: the two-argument `narrow` is one line of library text
over `narrowOpen` and `fillEach`.

**The question.** Shall the two-argument `narrow` of decision 31 stay, written in the library over
a three-column rule (b), or shall `narrow` itself get the third column (a)?

*(Answered with the names: point 18.)*

**18. The names (2026-12-22).** The user, to way b of point 17: "But in this case,  narrow is not
narrow and should name like narrowAndFill". The user is right: in b the rule named `narrow`
narrows and lists. A name says what its rule does. That is decision 43, as read here and asked
back.

```anthill
-- the rule that takes a value from untyped code into a typed variable: three columns
narrow[A](?x, ?y: A, ?open)
-- library: the two-argument rule, which narrows and lists the parts when it ends
rule narrowAndFill[A](?x, ?y: A) :- narrow[A](?x, ?y, ?open), fillEach(?open)
```

Three programs, over `rule srcOpen(?r) :- ?r <=> [true, ?]`:

```anthill
-- lists the parts when the goal ends
rule useA(?l: List[Bool]) :- srcOpen(?r), narrowAndFill[List[Bool]](?r, ?l), ?l <=> [?, false]
-- lists the parts at the end of its own clause
rule useB(?l: List[Bool]) :- srcOpen(?r), narrow[List[Bool]](?r, ?l, ?open), ?l <=> [?, false], fillEach(?open)
-- leaves the parts with no value
rule useC(?l: List[Bool]) :- srcOpen(?r), narrow[List[Bool]](?r, ?l, ?)
```

*What it changes.* Decision 31 has `narrow` with two columns: it gets the third. In the draft,
line 163 writes the rule, and 7 lines write a `narrow` goal with two arguments (187, 317, 318,
372, 386, 480, 629). Each goal becomes `narrowAndFill`, or `narrow` with the third argument and a
`fillEach` goal. They are written again with the other changes of decisions 39 to 43.

*Decision 31's rule, read with decision 41, is `narrowAndFill` already.* Its text is
`rule narrow[A](?x, ?y: A) :- ?y <=> ?x`. The typed `?y` gets the value in that clause. By
decision 41 the parts are listed at the end of the clause in which a typed variable gets the
value: here, at the end of that rule. So the two-column rule lists, with no special treatment.
Only its name was wrong. The library has one of these two texts, and they say the same:

```anthill
-- as decision 31 writes it, under the new name
rule narrowAndFill[A](?x, ?y: A) :- ?y <=> ?x
-- written over the three-column rule
rule narrowAndFill[A](?x, ?y: A) :- narrow[A](?x, ?y, ?open), fillEach(?open)
```

*Where the three-column `narrow` comes from.* It cannot be a typed clause with `?y <=> ?x` in its
body: such a clause lists at its own end, as just said. So the build gives it for every type,
as it gives `check` and `fill` today (point 17: "a check that gives the list out"). It tests the
value, joins `?y` with it, and gives the list. Not built.

*What the three programs answer* (read from the rules, not run):

| goal | the second element of the list | answers |
|---|---|---|
| `useA(?l)` | listed when `narrowAndFill` ends: `true`, then `false`. The next goal keeps `false` | `[true, false]` |
| `useB(?l)` | gets `false` from `?l <=> [?, false]`. `fillEach` then has nothing to list (decision 39) | `[true, false]` |
| `useC(?l)` | stays with no value | `[true, ?]` |

*The other crossing, in the same two rules.* Where a typed variable is passed to an untyped rule,
typing writes for that clause what a program would write with these rules: `narrow` at the goal,
and `fillEach` at the end of the clause (decision 41). Over
`rule ownOpen(?l: List[Bool]) :- srcOpen(?l)` the stored body is
`srcOpen(?v), narrow[List[Bool]](?v, ?l, ?open), fillEach(?open)`.

**The question.** Is this the reading: `narrow[A](?x, ?y, ?open)` with three columns, and in the
library `narrowAndFill[A](?x, ?y)` over it?

*Answered (2026-12-22):* "yes, lets go in this way".

### 2.46 The fill and a `forall`; the word "cell" (2026-12-22)

Nothing new is asked here. The open question is §2.45, point 6, written again without the word
"cell", and once more in its point 7, without "becomes a variable".

**1. The user's messages.** "So, we should add fill also at the end of 'forall' scope" and "what
is cell?"

**2. The answer.** The rule is one rule for every scope: a typed variable is listed at the end of
the scope that owns it. No goal is added at the end of a `forall`, because a `forall` owns no
variable that can be listed. Points 3 and 4 show it.

**3. What a `forall` does today.** `docs/measurements/077-review/forall-shared.anthill`; what the
build of 2026-12-21 answers is in `forall-shared-today.txt`.

```anthill
rule eq2(?a: Colour, ?b: Colour) :- ?a <=> ?b
rule allSame(?l: List[Colour]) :- (forall ?x in ?l: eq2(?x, ?y))
rule colour(?x: Colour) :- true
rule anyColU(?a) :- true                  -- no written type, and today's build gives it none
```

| goal | answer today |
|---|---|
| `allSame([red, red])` | `true` |
| `allSame([red, green])` | no solutions |
| `(forall ?x in [red, ?z]: anyColU(?x))` | one answer, `?z = ?_`: `?z` has no value |
| `(forall ?x in [red, ?z]: colour(?x))` | `?z` is `red`, `green`, `blue` |
| `(forall ?x in ?l: anyColU(?x))` | conditional: the `forall` waits for `?l` |

- **`?y`** is one variable for all the elements: `allSame([red, green])` has no solution. The spec
  says the same: "any other variables in the body are ordinary rule variables, shared with the
  surrounding clause". So `?y` is the clause's variable.
- **`?x`** is no variable of its own. In each round it stands for one element of the list. The
  `forall` waits until the list is there, and it does not wait for the elements. If an element is
  a variable with no value, as `?z` is, then `?x` stands for that variable.
- Today `colour` lists `?z`: a rule lists at its own column today. `anyColU` has no typed column,
  and `?z` is left with no value.

*A difference between the spec and the build, noted and not asked.* kernel-language says: "The
collection is any term that evaluates to a ground `cons`/`nil` list (or list literal); a
collection that is not yet ground when the goal is reached is carried as an undischarged
residual". The third line of the table is a list that is not ground, and the build decided it.

**4. Where each variable is listed under the rule.**

| variable | the scope that owns it | where it is listed |
|---|---|---|
| `?y`, written only inside the `forall` | the clause | at the end of the clause |
| `?z`, an element of the list | the clause or the query that wrote `?z` | at the end of that clause or query |
| `?x` | none: it stands for an element | nowhere |

Written by hand and run on today's build (the same file). `qOpenAny` stands for the query that
wrote `?z`.

| the rule, by hand | goal | answer |
|---|---|---|
| `rule allAnyW(?l) :- (forall ?x in ?l: anyTwoU(?x, ?y)), SortDomain[Colour].fill(?y)` | `allAnyW([red, green])` | `true` |
| `rule openListW() :- (forall ?x in [red, ?z]: isRedU(?x)), SortDomain[Colour].fill(?z)` | `openListW()` | `true` |
| `rule qOpenAny(?z) :- (forall ?x in [red, ?z]: anyColU(?x)), SortDomain[Colour].fill(?z)` | `qOpenAny(?z)` | `red`, `green`, `blue` |

A fill at the end of the body of the `forall` would list `?z` in the middle of the clause, before
the goals that follow the `forall`. That is the order that decision 40 moved away from.

The second form, `(forall(?x), A -: C)`: its `?x` stands for any value. It gets no value, and it
is not listed: a list of values would change "for all" into "for each value of the type". This is
read from the spec, and not run.

**5. A side of `|`: here the place does matter (noted, not asked).**

```anthill
rule orEndW()  :- (anyListU(?m) & isOneU(?m) | true), SortDomain[List[Bool]].fill(?m)
rule orSideW() :- (anyListU(?m) & isOneU(?m) & SortDomain[List[Bool]].fill(?m) | true)
```

`?m` is written only in the left side of `|`. Measured, by hand: `orEndW()` answers `true`, and
the search does not end. On the right side `?m` has no value, and the fill at the end of the
clause lists the lists of booleans. `orSideW()` answers `true`, and the search ends. So the fill
of `?m` should stand at the end of the side that writes it. That makes a side of `|` a scope that
owns the variables that only it writes. It is a question of its own.

**6. "Cell".** It was my word for one element of a list, and it is no term of Anthill. In
`[true, ?]` the list has two elements. The first is `true`. The second is written `?`: a variable
with no name, and it has no value. §2.45, point 6 says "element" now. Earlier sections of this
record still have the word; it means the same there.

### 2.47 Written, and compiled by hand, side by side: the earlier programs (2026-12-22)

Nothing is asked here. It is the form of §2.45, point 8, for the programs of §2.44 to §2.46. The
compiled text is by hand: rules with no written type, and the fill goal written out. It is in
`docs/measurements/077-review/fill-byhand.anthill` and `forall-shared.anthill`. A name that ends
in `U` or `W` is the by-hand rule. A rule whose name begins with `q` stands for the query. Each
answer is what today's build gives for the by-hand text.

**1. `noRed`.** Added: the fill of `?c`, which only the body of `noRed` writes.

```anthill
-- written (fill-scope.anthill)
rule isRed(?x: Colour) :- ?x <=> red
rule noRed() :- not(isRed(?c))
-- compiled by hand
rule isRedU(?x) :- ?x <=> red
rule noRedW() :- not(isRedU(?c)), SortDomain[Colour].fill(?c)
```

`noRedW()`: `true`.

**2. `existsOne`, `existsNone`.** Added: the fill of `?m`. Nothing is added to `anyList`, `isOne`
and `isNil`: their variable is a variable of the rule head, so it is the caller's.

```anthill
-- written (fill-once.anthill, fill-endless.anthill)
rule anyList(?l: List[Bool]) :- true
rule isOne(?l: List[Bool]) :- ?l <=> [true]
rule isNil(?l: List[Bool]) :- ?l <=> nil
rule existsOne() :- anyList(?m), isOne(?m)
rule existsNone() :- anyList(?m), isOne(?m), isNil(?m)
-- compiled by hand
rule anyListU(?l) :- true
rule isOneU(?l) :- ?l <=> [true]
rule isNilU(?l) :- ?l <=> nil
rule existsOneW() :- anyListU(?m), isOneU(?m), SortDomain[List[Bool]].fill(?m)
rule existsNoneW() :- anyListU(?m), isOneU(?m), isNilU(?m), SortDomain[List[Bool]].fill(?m)
```

`existsOneW()`: `true`, and the search ends. `existsNoneW()`: no solutions, and the search ends.

**3. `both`, and the query `both(?l)`.** Nothing is added to `both`. The query wrote `?l`, so the
query ends with the fill of `?l`.

```anthill
-- written (fill-once.anthill)
rule both(?l: List[Bool]) :- anyList(?l), isOne(?l)
-- compiled by hand
rule bothU(?l) :- anyListU(?l), isOneU(?l)
rule qBoth(?l) :- bothU(?l), SortDomain[List[Bool]].fill(?l)            -- the query
```

`qBoth(?l)`: `[true]`, and the search ends.

**4. `wrapOne`, way A.** Added: the fill of `?e` at the end of `wrap`, which only the body of
`wrap` writes. It lists the lists of booleans before `?l <=> [[true]]` runs.

```anthill
-- written (fill-up.anthill)
rule wrap(?l: List[List[Bool]]) :- ?l <=> [?e]
rule wrapOne(?l: List[List[Bool]]) :- wrap(?l), ?l <=> [[true]]
-- compiled by hand
rule wrapW(?l) :- ?l <=> [?e], SortDomain[List[Bool]].fill(?e)
rule wrapOneAW(?l) :- wrapW(?l), ?l <=> [[true]]
rule qWrapOneA(?l) :- wrapOneAW(?l), SortDomain[List[List[Bool]]].fill(?l)      -- the query
```

`qWrapOneA(?l)`: `[[true]]`, and the search does not end.

**5. `wrapOne`, way B: the goal that gives the value first.**

```anthill
-- written (fill-up.anthill)
rule wrapOneB(?l: List[List[Bool]]) :- ?l <=> [[true]], wrap(?l)
-- compiled by hand
rule wrapOneBW(?l) :- ?l <=> [[true]], wrapW(?l)
rule qWrapOneB(?l) :- wrapOneBW(?l), SortDomain[List[List[Bool]]].fill(?l)      -- the query
```

`qWrapOneB(?l)`: `[[true]]`, and the search ends.

**6. `wrapOne`, way C: `?e` in the rule head.** `wrapC` gets no fill: `?e` is the caller's. The
caller `wrapOneC` writes `?e` only in its body, so it ends with the fill of `?e`.

```anthill
-- written (fill-up.anthill)
rule wrapC(?l: List[List[Bool]], ?e: List[Bool]) :- ?l <=> [?e]
rule wrapOneC(?l: List[List[Bool]]) :- wrapC(?l, ?e), ?l <=> [[true]]
-- compiled by hand
rule wrapCW(?l, ?e) :- ?l <=> [?e]
rule wrapOneCW(?l) :- wrapCW(?l, ?e), ?l <=> [[true]], SortDomain[List[Bool]].fill(?e)
rule qWrapOneC(?l) :- wrapOneCW(?l), SortDomain[List[List[Bool]]].fill(?l)      -- the query
```

`qWrapOneC(?l)`: `[[true]]`, and on today's build the search does not end: today's build gives
`wrapCW`'s columns a type and a fill of its own (§2.45, point 3). With `wrapCW`'s one goal written
in place of the goal `wrapCW(?l, ?e)` (`inlineC(?l)`): `[[true]]`, and the search ends.

**7. A variable written only inside a `forall`** (`forall-shared.anthill`). Added: the fill of
`?y` at the end of the clause. Nothing is added at the end of the `forall` (§2.46).

```anthill
-- written
rule anyTwo(?a: Colour, ?b: Colour) :- true
rule allAny(?l: List[Colour]) :- (forall ?x in ?l: anyTwo(?x, ?y))
-- compiled by hand
rule anyTwoU(?a, ?b) :- true
rule allAnyW(?l) :- (forall ?x in ?l: anyTwoU(?x, ?y)), SortDomain[Colour].fill(?y)
```

`allAnyW([red, green])`: `true`.

**8. A variable written only in one side of `|`** (`forall-shared.anthill`). Not decided: §2.46,
point 5.

```anthill
-- written
rule oneOrTrue() :- (anyList(?m) & isOne(?m) | true)
-- compiled by hand, with the fill at the end of the clause
rule orEndW() :- (anyListU(?m) & isOneU(?m) | true), SortDomain[List[Bool]].fill(?m)
-- compiled by hand, with the fill at the end of the side that writes ?m
rule orSideW() :- (anyListU(?m) & isOneU(?m) & SortDomain[List[Bool]].fill(?m) | true)
```

`orEndW()`: `true`, and the search does not end. `orSideW()`: `true`, and the search ends.

### 2.48 The fill after decisions 39 to 43, in one place; item 1 of the draft's rule (2026-12-22)

Asked, and not answered yet: point 10. Points 13 and 17 to 35 are answered and applied. All five readings of §2.36 are approved (2026-12-23): the text of the draft from "The rule" to §10, and the thirteen changes to proposal 077. Both are applied the same day (§2.36, "Applied 2026-12-23"): the text is `docs/proposals/060-clause-level-requirements-and-typed-heads.md`. Point 36, a note on the build ticket, is answered and written. Readings 2 and 3 of §2.36, §3 to §6 of the draft, are approved (2026-12-23). Reading 2 of §2.36, §3 of the draft, is approved (2026-12-23). The rules are not built, and nothing of them was Point 37, decision 49 and proposal 060.1's example `tag[T]`, is answered: way A (decision 50).
run.

**1. The user's answer.** To §2.45, point 18: "yes, lets go in this way". So `narrow` has three
columns, and the two-argument rule that also lists is `narrowAndFill` (decision 43).

**2. Where the fill stands now, in one place.**

| | the rule | from |
|---|---|---|
| a | To list a typed variable is to give it each value of its type, one answer per value. A variable that has a value is not listed. Listing does not walk a value. | decision 39 |
| b | A rule lists nothing for a variable of its head. That variable is the caller's. | decision 40 |
| c | A clause lists the typed variables that it writes only in its body, when its body ends. A query lists its typed variables when its goals end. | decision 40; the user's translation of `noRed` (§2.45, point 2) |
| d | A value from untyped code is tested where a typed variable gets it. If a part of that value has no value, the clause in which the typed variable gets the value lists that part when its body ends. | decisions 38 and 41 |
| e | A program can write that step itself. `narrow[A](?x, ?y, ?open)` tests `?x`, gives it to the typed `?y`, and gives the list of the parts with no value. `fillEach(?open)` lists them. `narrowAndFill[A](?x, ?y)` does both. | decisions 42 and 43 |

A part with no value is tested when it gets a value. The draft's §3 says so already (lines 148 to
150): "If that value, or a part of it, is not there yet, it is tested when it is there". That
stays. Without it, untyped code that still holds the part could give it a value of another type
after the test.

**3. What a program sees.**

```anthill
namespace m
  import anthill.prelude.{List, Bool}

  sort Colour
    entity red
    entity green
    entity blue
  end

  rule colour(?c: Colour) :- true
  rule isRed(?c: Colour) :- ?c <=> red
  rule pass(?c: Colour) :- colour(?c)
  rule hasRed() :- colour(?c), isRed(?c)

  rule srcOpen(?r) :- ?r <=> [true, ?]
  rule ownOpen(?l: List[Bool]) :- srcOpen(?l)
end
```

| query | what is listed, and by whom | answers |
|---|---|---|
| `colour(?c)` | `?c` is the query's variable. `colour` lists nothing. The query lists `?c` when its goal ends | `red`, `green`, `blue` |
| `pass(?c)` | the same: `pass` and `colour` list nothing, and the query lists `?c` once | `red`, `green`, `blue` |
| `hasRed()` | `?c` is written only in the body of `hasRed`. `isRed` gives it `red`. When the body ends `?c` has a value, and nothing is listed | `true` |
| `ownOpen(?l)` | `srcOpen` gives `[true, ?]`, a value from untyped code. `ownOpen` tests it. The second element has no value, and `ownOpen` lists it when its body ends. The query lists nothing: `?l` has a value | `[true, true]`, `[true, false]` |

**4. Item 1 of the draft's rule.**

*Draft now* (`060-draft.md`, lines 32 to 35, word for word):

> 1. **The type tests and lists.** A value that nothing proves is tested before `?x` gets it, and
>    `?x` gets it only if the test holds. Such a value comes from an untyped column, or from `<=>`
>    with a value that has no proof (§3). A proven value is not tested. If `?x` has no value when
>    the body ends, the column's fill gives it each value of `T`, one answer per value.

*New.* The first three sentences are as they were. The last sentence is replaced by a second
paragraph:

> 1. **The type tests and lists.** A value that nothing proves is tested before `?x` gets it, and
>    `?x` gets it only if the test holds. Such a value comes from an untyped column, or from `<=>`
>    with a value that has no proof (§3). A proven value is not tested.
>
>    A typed variable that has no value is listed: it gets each value of its type, one answer per
>    value. A clause lists the typed variables that it writes only in its body, when its body
>    ends. A query lists its typed variables when its goals end. The rule lists nothing for `?x`:
>    a variable of the rule head is the caller's. If a part of a tested value has no value, that
>    part is listed when the body ends. Listing does not walk a value: a variable that has a value
>    is not listed.

*Why.* The user's decisions. 40: "rule have no checks and fills for input,  but instead when
logical variable instantiated,  fill is generated at the end of scope", and "when we type query,
we add fill at the end of the query". 39: "for alread filled logical variable -  fill should be
noop". 41: the part with no value is listed by the clause in which the typed variable gets the
value ("way1").

The other items of the rule, 2 to 6, do not change.

**5. What follows in the draft, once item 1 is settled.** Each is shown once, old and new, after
the answer to point 7:

- §1: the paragraph on what a typed column does (lines 63 to 67), two lines of its table (71 and
  73), and "The fill stands after the body" (lines 78 and 79);
- §2: "No fill runs there" (line 104);
- §3: a new variable at a typed column (lines 152 to 155), an operation has no fill (lines 157
  and 158), "A call runs no test in the rule that it calls" (lines 237 to 240), and the paragraph
  on the cut (lines 242 to 245), which goes away: it was never approved, and no rule for a cut is
  needed (§2.44, point 6);
- §3: `narrow` with three columns, and `narrowAndFill` (line 163, and the 7 goals of §2.45,
  point 18);
- the changes to proposal 077 (change 4, and line 631).

**6. Open, and item 1 does not wait for it.**

- A variable that is written only in one side of `|` (§2.46, point 5). If the side is to list it,
  §1 gets one sentence more.
- A variable of a clause's own that is tied to no variable of the rule head, in a type with
  values without end (`hasList()`, §2.44, point 6). Item 1 lists every value, as the user's
  translation of `noRed` does. `hasList()` then answers `true` and the search does not end, as
  today.

**7. The question.** Shall item 1 of the draft's rule read as the new text of point 4?

*(Not answered: the user could not read the new text. Points 8 to 10.)*

**8. "What this sentence is about? Where is translation?" (2026-12-22)** The user, to the first
sentence of the new paragraph: "A typed variable that has no value is listed: it gets each value
of its type, one answer per value.  --  Sorry,  at first I can't. get it without context,  second
-- I think we have speak about translations of typed into untyped.  What this sentence is about?
Where is translation?  Maybe I can't get because I does not see cotnext". Then: "What means 'is
listed'. ?    During what process?!" Then: "Show (or point me at file) -- where I can read this
to understand.  It mean, that it should be chapter, or something like so". And, to a run that I
had started: "Why you run measurement script,  when nothing is not implemented ?!!"

The user is right on each.

- The sentence gave what a program sees, and left out the translation that gives it. "Is listed"
  named no process. It meant: while a query is answered, the goal `SortDomain[T].fill(?b)` runs
  for a variable that has no value, and gives it the values of its type. The goal is in the text
  because the translation added it, when the program was compiled.
- The translation was in no one place. It is now a chapter of its own:
  [`060-translation.md`](060-translation.md). What it is for, the two moments, the four steps of
  the translation, what each added goal does, one program written and translated, and three
  queries step by step.
- The run measured nothing of the new rules: they are not built. It was the first four lines of
  the chapter's translated text, written by hand, on today's build (`rule-item1.anthill`,
  `rule-item1-written.anthill`, answers in `rule-item1-today.txt`). They give the same answers
  as the written program. It was not needed for the question.

**9. The "New" text of point 4 is taken back.** Item 1 is worded again after the chapter is
read, in the chapter's words: which goal the translation adds, at the end of which body, and what
the goal does while a query is answered.

**10. The question.** Does the chapter `060-translation.md` say the translation as the user means
it?

**11. Step 2 of the chapter, read against decision 40 (2026-12-22).** The user, reading the
chapter: "I reasd step 2:  For each typed variable ?b, of type T, that the clause writes only in
its body, it adds the goal SortDomain[T].fill(?b) at the end of the body.    --  but we decide do
not  include fill(?x) where x is a typed variable written in head."

Step 2 and the decision say the same. The decision is step 1: no `fill` goal for a variable that
the rule head writes. Step 2 is about the other variables, those that the rule head does not
write. The old wording, "that the clause writes only in its body", was easy to read past, and
step 1 said "no goal", where step 3 does add `narrow` for a rule-head variable. Steps 1 and 2 of
the chapter are worded again: step 1 says "no `fill` goal" and that the body may write the
variable too; step 2 says "that the rule head does not write". Nothing in the rule changed.

| clause, as written | where `?c` is written | `fill` goal added to this clause |
|---|---|---|
| `rule colour(?c: Colour) :- true` | in the rule head | none |
| `rule pass(?c: Colour) :- colour(?c)` | in the rule head, and in the body | none |
| `rule hasRed() :- colour(?c), isRed(?c)` | in the body only | `SortDomain[Colour].fill(?c)`, at the end |
| the query `colour(?c)` | a query has no rule head | `SortDomain[Colour].fill(?c)`, at the end |

The user, to the new wording (2026-12-22): "chamgre of step - ok".

**12. An example with type parameters and nested types (2026-12-22).** The user: "translation
does not include example with non-trivial threading and complex types." The chapter's example
had one closed sort, `Colour`, and `List[Bool]`: no type parameter, so no `SortDomain` that a
caller passes. The chapter has a new §6, "Type parameters and nested types" (its "Today's build"
is §7 now, and "What this chapter leaves out" §8).

- The rule is the spec's (kernel-language §5.3, draft §7): a rule holds the `SortDomain` of each
  type parameter that its typed columns name, and each caller passes it. A type with no parameter
  in it: the compiler finds its `SortDomain` when the program is compiled. A type written with the
  caller's own parameter: put together from the one that the caller holds.
- What the translation changes is the goal that reads it: the `fill` goal at the end of the
  clause that writes the variable, or `narrow`. Today the called rule reads it, for its own
  rule-head column.
- The translated text keeps the brackets: a bracket at a rule head says that the clause holds the
  `SortDomain`, and a bracket at a goal says which one the goal passes.
- The program: `rule dup[E](?l: List[E]) :- ?l <=> [?x, ?x]`, `rule dupPairs[F](?l:
  List[Pair[F, Bool]]) :- dup[Pair[F, Bool]](?l)`, `rule colourDups(?l: List[Pair[Colour, Bool]])
  :- dupPairs[Colour](?l)`, and a value from untyped code at a type parameter, `rule take[E](?l:
  List[E]) :- srcAny(?l)` over `rule srcAny(?r) :- ?r <=> [pair(a: red, b: ?), ?]`. Translated:
  `rule dup[E](?l) :- ?l <=> [?x, ?x], SortDomain[E].fill(?x)` and `rule take[E](?l) :-
  srcAny(?v), narrow[List[E]](?v, ?l, ?open), fillEach(?open)`; the other three as written, with
  no types at the columns.
- Read from the rules, not run: `colourDups(?l)` gives six answers, and
  `take[Pair[Colour, Bool]](?l)` twelve. Each entry of `?open` has the `SortDomain` of its own
  part: the field `b` with `Bool`'s, the second element with `Pair[Colour, Bool]`'s.

The chapter's "typed variable" had two kinds, and `?x` of `dup` is neither: `<=>` joins it with
an element of the typed `?l`. The definition now says "a variable that the typing of the clause
gives a type (kernel-language §5.3)", with that kind as the third.

I read "threading" as the passing of a `SortDomain` through type parameters, the word's use in
proposal 060 §2.3 ("How `fill` is threaded") and in the user's note of 2026-12-21 (§2.25). It is
asked whether that is what the user means.

*Answered (2026-12-22):* "yes - threading understanding is right".

**13. Item 1 of the draft's rule, worded from the chapter (2026-12-22).** It takes the place of
the "New" text of point 4, which point 9 took back. Answered on 2026-12-22, after the corrections
of its wording that are told below: "ok.  Maybe better add example in spec". Applied to the draft
the same day (point 16).

A correction of the chapter first. Its §1 and step 1 said that the types "leave" the rule head.
The draft's §6 keeps them: the head of a clause is the term `TypedHead(relation, argument types,
arguments)`, and the argument types say which goals the clause applies to. So the chapter now
says: the types of the columns become data in the head term, and the search runs nothing for
them. No added goal changes by that. The new wording below does not say that the types leave.

*Draft now* (`060-draft.md`, lines 30 to 35, word for word):

> A rule head may write a type on a column: `rule p(?x: T) :- body`.
>
> 1. **The type tests and lists.** A value that nothing proves is tested before `?x` gets it, and
>    `?x` gets it only if the test holds. Such a value comes from an untyped column, or from `<=>`
>    with a value that has no proof (§3). A proven value is not tested. If `?x` has no value when
>    the body ends, the column's fill gives it each value of `T`, one answer per value.

*New.* The first line gets two sentences that name the translation. Item 1 becomes two items, one
for the test and one for the fill. Items 2 to 6 keep their text and become 3 to 7. No sentence of
the draft points to an item by its number.

> A rule head may write a type on a column: `rule p(?x: T) :- body`. When the program is loaded,
> the translation can add three kinds of goal, described below, to the program's clauses:
> `narrow`, which tests a value (item 1), and `fill` and `fillEach`, which give values (item 2).
> It adds no other goal, and to a clause that needs none of the three it adds nothing. When a
> query is answered, the added goals run.
>
> 1. **The type tests.** Where a goal of `body` gives `?x` a value that nothing proves, the
>    translation adds a test after that goal: the goal `narrow` (§3). When a query is answered,
>    the test runs the check of `T` on the value, and `?x` gets the value only if the check holds.
>    Such a value comes from an untyped column, or from `<=>` with a value that has no proof (§3).
>    The translation adds no test for a proven value.
> 2. **The type lists.** For each variable `?b` that a clause writes in its body and not in its
>    rule head, and that has a type `B`, the translation adds the goal `SortDomain[B].fill(?b)` at
>    the end of that body. For a query, it adds the goal at the end of the query. When a query is
>    answered and `?b` has no value, the goal gives `?b` each value of `B`, one answer per value.
>    If `?b` has a value, the goal does nothing. The translation adds no `fill` goal for a
>    variable of a rule head: the clause of `p` gets none for `?x`. If `?x` has no value when the
>    body of `p` ends, its values come from the `fill` goal of the clause or the query where that
>    variable is in no rule head. With each test of item 1, the translation adds one more goal at
>    the end of `body`: the goal `fillEach` (§3). The test gives `fillEach` the parts of the
>    tested value that have no value. When a query is answered, `fillEach` gives each of them the
>    values of its type, in the same way.

*Three wordings changed before the text was answered (2026-12-22, when the user asked "what is
the next question?").* The first line said that the goals "do the work of the type": it says now
that they run, and where the rule says what each does. Item 2 named the type of `?b` with the
letter `T`, which is the type of `?x`: it is `B` now. Its last sentence said "If a tested value
has a part with no value, the translation adds one more goal": that joined a fact of the run to
a step of the load. The translation adds `fillEach` with each test, and whether a part has no
value is seen when a query is answered.

*The first line, once more (2026-12-22).* The user stopped at it: "When the program is loaded, the
translation adds goals to the program's clauses.  -- what goals ?" It did not name them. It names
the three now, and says that the translation adds no other goal (step 4 of the chapter's §3: "It
changes nothing else"). The user, after the new line was shown: "I mean,  that reader,  when read
that goal will be added,  will ask - what goal.  I.e. it is unclear, about what goals this texts.
goals,  described below", and then "ok". And, the same day: "better say - can add (because if all
typed - goals are not added). and in 3 kind of goals, add "described below"". Both are in the
first line now: "can add", "described below", and one clause that says the user's reason, that a
clause which needs none of the three gets nothing. Items 1 and 2 were answered next (point 16).

*Item 2, its order (2026-12-22, before it was read).* It began "The translation adds no `fill`
goal to the clause of `p` for `?x`: a variable of the rule head is the caller's variable". The
user could not read "the caller's variable" earlier in the session. Item 2 now states the rule
for a variable of the body first. Then it says that a variable of a rule head gets no `fill`
goal, and where its values come from, in the chapter's words (step 1 of its §3). No goal and no
place of a goal changes.

*Why.*

- The old last sentence gives the fill to the column of `p`. Decision 40 takes it from there:
  "rule have no checks and fills for input,  but instead when logical variable instantiated,  fill
  is generated at the end of scope", and "when we type query,  we add fill at the end of the
  query".
- "If `?b` has a value, the goal does nothing" is decision 39: "for alread filled logical variable
  -  fill should be noop".
- The last three sentences of item 2 are decision 41 (the part with no value gets its values at
  the end of the clause in which the typed variable gets the value), with the goal that decisions
  42 and 43 name.
- Each sentence says who acts and when, as the user asked: "Where is translation?", "What means
  'is listed'. ?    During what process?!"

*Where each sentence is in the chapter* ([`060-translation.md`](060-translation.md)): the test is
step 3 of its §3, the fill is steps 1 and 2, what a goal does when a query is answered is its §4,
and the programs are its §5 and §6.

*What the new text does not settle.* Item 2 speaks of a variable that has a type `T`. The draft's
§4 has one more case (lines 272 and 273): "An argument that is a new variable with no type (§3)
is matched with every clause, and each clause's fill gives it values of its own type." Over `rule
p(?x: Int64, ?y: String) :- …` and `rule p(?x: String, ?y: String) :- …`, the `?x` of the query
`p(?x, ?y)` has no one type, so no one `fill` goal can be written for it at the end of the query;
and decision 40 leaves a clause no fill of its own. For `Int64` and `String` nothing is seen:
their fill gives no values. For two clauses at types with few values, `Colour` and `Bool`, it is.
It is a question of its own, asked when §4 is gone through. Item 2 does not wait for it.

**14. Is `SortDomain[T]` passed beside `SortDomain[List[T]]`? (2026-12-22)** The user: "Hmm,  let
think - if we have SortDomain[List[T]],  need we pass SortDomain[T] to check[Lisst[T]]  ?"

No. Read from kernel-language §5.3, not run. `List`'s provision is conditional on its element's:
`List provides SortDomain[List[T]] :- SortDomain[T]`. The condition is a part of the provider. So
whoever has the `SortDomain` of `List[T]` has the `SortDomain` of `T` inside it. `List`'s check
takes it out for an element, `rule checkCase(cons(head: ?h, tail: ?t)) :- check(?t),
SortDomain[T].check(?h)`, and runs the same provider on the rest of the list.

Something is put together only in the other direction: a clause that holds the `SortDomain` of
its type parameter `E`, and has a goal at `List[E]`, makes `List`'s provider with the held one as
its condition, and passes that one provider. In the chapter's §6, `narrow[List[E]]` in `take` is
such a goal. The entries of `?open` get their `SortDomain` in the same way: the check has, at each
place of the value, the `SortDomain` of the part that stands there.

The chapter's §6 says it now as the fifth point of its rule, with the spec's text of `List`'s
check.

**15. A provider for each `T`? (2026-12-22)** The user, to point 14: "I can't undertstand -- we
have instance of SortDomain[T] for each T ?", and then, before the answer: "providers are
instantiated at the call, and required conditions should be resolved and instantiated at call
place (or should be in requires in a place of a call)."

The second message is the rule, and it answers the first. Read from kernel-language §5.3 and
proposal 060 §2.3, not run. The clauses of `SortDomain` are one per sort: `List` has one `fill`
and one `check`, for every `T`. No provider is kept for each type. A goal that names a type gets
the provider of that type instantiated at that goal. The conditions of the provision are found
and instantiated there too, and they are parts of the provider: 060 §2.3 writes `Wrap[Colour]`'s
as `Dictionary(…, D_Colour, impl: Wrap)`. A condition at a type parameter of the clause that has
the goal cannot be found there. It is a requirement of that clause, and the clause's caller passes
it: "If the caller holds no `SortDomain` there, the citation is refused at load" (kernel-language
§5.3). A rule has that requirement with no line written, for each type parameter that its typed
columns name (draft §7: "A typed column at a type parameter is such a requirement too"). An
operation writes `requires SortDomain[X]`.

This is the answer of point 14 in other words: the provider of `List[T]` is instantiated with the
provider of `T` as its part, so nothing more is passed for `T`.

The chapter's §6 states its rule in the user's words now, in three points, with a table of five
types and the provider of each. The five points that it had said the same from the side of the
rule that is called. No example and no table of the chapter changes.

**16. The rule is applied to the draft, with an example (2026-12-22).** The user, to items 1 and
2 as shown: "ok.  Maybe better add example in spec". Read as: the two items are approved, and the
text of the proposal gets an example of them. "Spec" is read as the draft of proposal 060, and not
as `docs/kernel-language.md`, which stays as it is until the rules are built.

Applied to `060-draft.md`: the first line and items 1 and 2 as point 13 has them; the old items 2
to 6 are 3 to 7; a paragraph "2026-12-22" under the Status.

The example stands under the rule. It is the program of the chapter's §5 without `pass`: written,
translated by hand, a table of the goal that each item adds and why, and a table of three queries
with their translation and their answers. Shown to the user and asked: "Is this the example you
meant, at this place under the rule?" Answered: "yes". It adds about 300 words.
The file 060 was planned at about 1 800 words of 2 000. §1 has a program of its own and a
paragraph that says the rule once more: when §1 is rewritten they go, which takes the words back.

Not in the draft: an example with a type parameter of a rule and a nested type (the chapter's
§6). Its place is the draft's §7, a later piece.

Not rewritten yet, and the next piece: the sentences of §1 that give the rule's own column a fill
("the fill of `T` gives it each value of `T`", the rows for `colour(?x)` and
`twoColours([red, ?c])`, "The fill stands after the body"). After them, the sentences of §2, §3,
§4, §8 and §9 and of the changes to 077 that say the same.

**17. §1 of the draft, written for items 1 and 2 (2026-12-22).** Asked with the old and the new
text as below. Answered: "yes". Applied to the draft the same day.

*Draft now* (`060-draft.md` §1, word for word). First its own program: `sort Colour`, and
`rule colour(?x: Colour) :- true`, `rule fromBody(?x: Colour) :- ?x <=> red`,
`rule twoColours(?l: List[Colour]) :- true`. Then:

> A typed column `?x: T` does two things when a goal of the rule runs. It tests: a value that
> nothing proves is tested with the check of `T` before `?x` gets it. A goal of the body gives
> such a value at an untyped column, and so does `<=>` with a value that has no proof (§3). A
> proven value is not tested. It lists: if `?x` has no value when the body ends, the fill of `T`
> gives it each value of `T`. `check` and `fill` are the two rules of the type's `SortDomain`
> (proposal 077).
>
> | goal | answers | what the typed column does |
> |---|---|---|
> | `colour(?x)` | `red`, `green`, `blue` | `?x` has no value when the body ends, so the fill lists |
> | `fromBody(?x)` | `red` | nothing: the body writes `red`, and the load has proven that it is a `Colour` |
> | `twoColours([red, ?c])` | `?c` is `red`, `green`, `blue` | the load has proven `red`, and the fill lists `?c` |
>
> None of the three goals tests a value: no value in them is without a proof. `own` in §3 is a
> rule that tests.
>
> The fill stands after the body. In front of the body it would list a recursive type without
> end, before the body could refuse anything.
>
> The fill lists by size, smallest first. So a reader can take part of an infinite domain:
> `colour.takeN(2)` reads two colours. A type with too many values to list, such as `Int64`, has
> a fill that lists nothing. It leaves the variable with no value. A value that the variable gets
> later is proven, or is tested before the variable gets it, as any value is.

"A second spelling" follows, and does not change.

*New.*

> **What this section is for.** The rule says where the translation adds a goal. This section
> says what each added goal does when a query is answered, and why a `fill` goal stands at the
> end.
>
> `check` and `fill` are the two rules of a type's `SortDomain` (proposal 077). `narrow` and
> `fillEach` are rules of the library (§3).
>
> | goal | what it does when a query is answered |
> |---|---|
> | `SortDomain[B].fill(?b)`, and `?b` has a value | nothing. It does not go into the value |
> | `SortDomain[B].fill(?b)`, and `?b` has no value | it gives `?b` the first value of `B`. Each time one more answer is read, it gives `?b` the next value. After the last value it gives no more answers |
> | `narrow[T](?v, ?x, ?open)` | it tests the value of `?v` with the check of `T`. If the test does not hold, the goal gives no answer. If it holds, `?x` gets the value, and `?open` gets the parts of the value that have no value, each with the `SortDomain` of its type |
> | `fillEach(?open)` | for each part in `?open`, what a `fill` goal does for a variable |
>
> Item 2 holds for a variable inside a value too. Over `rule twoColours(?l: List[Colour]) :-
> true`, the query `twoColours([red, ?c])` writes `?c`, and the typing gives `?c` the type
> `Colour`. The query is translated to `twoColours([red, ?c]), SortDomain[Colour].fill(?c)`. Its
> answers have `?c` as `red`, then `green`, then `blue`.
>
> **Why a `fill` goal stands at the end.** The goals of the body run first. If one of them gives
> the variable a value, the `fill` goal does nothing. If the `fill` goal stood in front, it would
> give each value of the type in turn, and the body would test each. For a recursive type, such
> as a list, the values have no end, and neither has the search after the last answer.
>
> **The order of the values.** A `fill` goal gives the values by size, smallest first. So a
> reader can take a part of an infinite domain. Over `rule anyList(?l: List[Bool]) :- true`, the
> query `anyList(?l)` gives `[]`, then `[true]`, then `[false]`, and so on for as long as answers
> are read. A type with too many values to give, such as `Int64`, has a `fill` that gives none.
> It leaves the variable with no value. A value that the variable gets later is proven, or is
> tested before the variable gets it, as any value is.

*Why.*

- §1's program and its first paragraph said the rule once more, with the fill at the rule's own
  column. The rule and the example under it say it now. Of the old table, `colour(?x)` and
  `fromBody(?x)` are in the example (`colour(?c)`, `isRed`); `twoColours([red, ?c])` is kept as
  a sentence, because the example has no variable inside a written value.
- The table of the four goals is the chapter's §4. It has what the rule's two items do not say:
  that a `fill` goal does not go into a value (decision 39), that the values come one at a time,
  as answers are read, and that each part in `?open` has its `SortDomain` (decision 42).
- "The fill stands after the body" was the fill of the rule's own column. The `fill` goal stands
  at the end of the body, or of the query, that writes the variable (decision 40). The reason is
  the old one, said for that place.
- `colour.takeN(2)` is a rule read by an operation. Item 2 says where a clause and a query get a
  `fill` goal, and it does not say it for such a reading. So the sentence takes a query,
  `anyList(?l)`. This is noted below, and not asked here.

*Noted, and not asked.* A rule read by an operation as a relation value: `colour.takeN(2)`, and
`Wrap[X].el.takeN(9)` of proposal 060 §2.3. With no fill in the clause of the rule, such a
reading gets values only if it gets a `fill` goal as a query does. My reading is that it is a
query, with the goal at its end. Nothing decided says it.

*Size.* The new §1 has about as many words as the old one. The rule grew by about 215 words and
the example adds about 290, so the file planned as 060 (the rule, §1, §2, §7, §8) is over 2 000.
The plan of three files in the draft's header is gone through again when the sections are
rewritten.

**18. Four sentences of §2 and §3 of the draft, written for items 1 and 2 (2026-12-22).** Asked
with the old and the new texts as below. Answered: "yes". Applied to the draft the same day. Each
of the four gave a rule a fill for its own column, or pointed to the
old §1. No rule changes: each is items 1 and 2 said at that place.

*Place 1, §2, under `anyColour`.*

> Draft now: `anyColour`'s column has no written type, so it has no type. No fill runs there, and
> nothing tests the value. A value that comes out of `anyColour` has no proof of a type (§3).
>
> New: `anyColour`'s column has no written type, so it has no type. The translation adds no goal
> for it: no test, and no `fill` goal. A value that comes out of `anyColour` has no proof of a
> type (§3).

*Place 2, §3, "A variable that the rule head types is proven in the whole body".* The user
stopped at this heading (2026-12-22): "-- what this mean ?!" It means: every goal of the body may
use the variable at the type that the rule head writes, and the load asks for no other proof of
it, wherever the goal is written. Over the draft's `src`, `isInts`, `viaSrc`, `own` and
`ownLate`: `viaSrc` is refused, because its `?l` is a variable of the body that `src` has at an
untyped column; `own` and `ownLate` load, because the rule head types `?l`; and `ownLate` writes
the two goals in the other order, which is what "the whole body" says. It is safe because the
translation adds the test where `src` gives the value: `rule own(?l) :- src(?v),
narrow[List[Int64]](?v, ?l, ?open), isInts(?l), fillEach(?open)`. The heading gets plainer words
(asked, and applied after the user's next message, below):

> Draft now: **A variable that the rule head types is proven in the whole body.**
>
> New: **A typed variable of the rule head has its type at every goal of the body.** The load
> asks for no other proof of it, wherever the goal is written.

The first "New" kept the words "a variable that the rule head types". The user (2026-12-22):
"I can't understand,  why we can't wruyte typed head argument,   or typed variabke in head.
v"ariable that the rule head types  ...." - hard to understad, types is verb or noun?" So the
draft and the chapter say "a typed variable of the rule head" now, and no sentence of them has
"types" as a verb: the heading, five more places of the draft (the row for `hasRed` in the
example under the rule, "The load types a clause", "The one exception is…", "A type in the rule
head proves its variable…", "The rule head types `?l`") and two of the chapter. Applied the same
day, the heading with them. No sentence changes what it says.

The two sentences after the heading do not change. Then:

> Draft now: A value that comes from there is tested before the variable gets it (§1). If that
> value, or a part of it, is not there yet, it is tested when it is there, and the variable gets
> it then. So no goal is given a value of another type.
>
> New: A value that comes from there is tested before the variable gets it: the translation adds
> the `narrow` goal after that goal (item 1 of the rule). If that value, or a part of it, is not
> there yet, it is tested when it is there, and the variable gets it then. If no goal of the body
> gives the part a value, `fillEach` gives it the values of its type at the end of the body (item
> 2). So no goal is given a value of another type.

*Place 3, §3, the new variable.*

> Draft now: A *new* variable is one that is not in the rule head and in no earlier goal of the
> body. Nothing can have given it a value. At a typed column of a rule it needs no proof, if no
> goal has it at an untyped column: the rule's fill gives it values. Over `rule hasColour() :-
> colour(?c)`, `colour`'s fill lists the colours for `?c`.
>
> New: A *new* variable is one that is not in the rule head and in no earlier goal of the body.
> Nothing can have given it a value. At a typed column of a rule it needs no proof, if no goal
> has it at an untyped column: the column gives it its type, and the translation adds its `fill`
> goal at the end of the body (item 2). Over `rule hasColour() :- colour(?c)`, the body is
> translated to `colour(?c), SortDomain[Colour].fill(?c)`.

*Place 4, §3, near its end.*

> Draft now: A call runs no test in the rule that it calls. The caller has proven each value that
> it passes, and a new variable has no value. Over `rule outer(?x: Colour) :- colour(?x)`, the
> goal `outer(?x)` answers the three colours. `outer`'s fill lists them once: `colour` is passed
> one of `outer`'s own typed columns, and runs no fill.
>
> New: A call runs no test and no `fill` goal in the rule that it calls, for the columns of that
> rule's head. The caller has proven each value that it passes, and a new variable has no value.
> Over `rule outer(?x: Colour) :- colour(?x)`, the query `outer(?x)` answers the three colours.
> Neither `outer` nor `colour` has a `fill` goal: `?x` is in both rule heads. The query writes
> `?x` in no rule head, so the `fill` goal stands at the end of the query, and it gives the three
> colours once.

*What these four leave for the pieces after them, each shown on its own.*

- `narrow` with three columns, and `narrowAndFill` (decision 43): the paragraph "`narrow` gives a
  value a type" of §3, and the goals of the examples that write `narrow` with two columns.
- "An operation has no fill: it gives its argument no value. So a new variable is not passed to
  an operation." The first sentence set an operation against a rule, whose fill gave the value.
  A rule has no fill for its columns now, so the reason has to be said again. It is a question.
- "A clause that holds a cut is the exception. There a rule that a goal calls runs its own
  fill". With no fill in a rule, the paragraph cannot stay as it is. It is a question.

*A correction of the chapter, found while this point was written.* Its §6 said that the check of
`narrow` puts a part with no value into `?open` "instead" of waiting on it. §2.45, the table of
point 11, has it otherwise, and so does the draft's §3: the check leaves a waiting test at the
part, and it also writes the part into the list. The chapter says so now. The answer to the user
on point 14 used the wrong word too.

**19. `narrow` with three columns in §3 of the draft, and `narrowAndFill` (2026-12-22).** Asked
with the old and the new text as below. Answered: "yes". Applied to the draft the same day.
Nothing here is new: it is decision 43 ("yes, lets go in this way", §2.45,
point 18), written into the draft's text.

*Draft now* (`060-draft.md` §3, word for word):

> **`narrow` gives a value a type.** The standard library has this rule:
>
> ```anthill
> rule narrow[A](?x, ?y: A) :- ?y <=> ?x
> ```
>
> Its first column has no type, so it takes any value. Its second column is typed. The body gives
> `?y` the value of `?x`. `?x` has no proof, so the value is tested before `?y` gets it (§1). If
> it is not an `A`, the goal has no answer. After the goal, `?y` is proven an `A`: it stands at a
> typed column. `?x` has no type, as before. So no variable changes its type inside a body.

*New.*

> **`narrow` gives a value a type.** The standard library has two rules for it:
>
> ```anthill
> narrow[A](?x, ?y: A, ?open)
> rule narrowAndFill[A](?x, ?y: A) :- narrow[A](?x, ?y, ?open), fillEach(?open)
> ```
>
> `narrow` has three columns. Its first column has no type, so it takes any value. Its second
> column is typed. The goal tests the value of `?x` with the check of `A`. If the value is not an
> `A`, the goal has no answer. If it is, `?y` gets the value. `?open` gets the list of the parts
> of the value that have no value, each with the `SortDomain` of its type. After the goal, `?y`
> is proven an `A`: it stands at a typed column. `?x` has no type, as before. So no variable
> changes its type inside a body.
>
> `narrow` has no clause written in Anthill. It is given with the library for every type, as
> `check` and `fill` are (proposal 077).
>
> The program says where the parts with no value get their values: where it writes
> `fillEach(?open)`. `narrowAndFill` is the two goals together, for a program that does not care
> where: the parts get their values when that goal ends. Over `rule srcOpen(?r) :- ?r <=>
> [true, ?]`:
>
> ```anthill
> rule useA(?l: List[Bool]) :- srcOpen(?r), narrowAndFill[List[Bool]](?r, ?l), ?l <=> [?, false]
> rule useB(?l: List[Bool]) :- srcOpen(?r), narrow[List[Bool]](?r, ?l, ?open), ?l <=> [?, false], fillEach(?open)
> rule useC(?l: List[Bool]) :- srcOpen(?r), narrow[List[Bool]](?r, ?l, ?)
> ```
>
> | goal | the second element of the list | answers |
> |---|---|---|
> | `useA(?l)` | gets `true`, then `false`, when `narrowAndFill` ends. The next goal keeps `false` | `[true, false]` |
> | `useB(?l)` | gets `false` from `?l <=> [?, false]`. `fillEach` then does nothing for it | `[true, false]` |
> | `useC(?l)` | stays with no value | `[true, ?]` |

The two paragraphs after it do not change: "A written check, `SortDomain[A].check(?x)`, is a goal
that tests a value…" and "A value with no proof is not passed at a typed position…".

*The goals of the draft that write `narrow` with two arguments.* Each becomes `narrowAndFill`
with the same two arguments. §2.45, point 18, says why this keeps what each example answers:
decision 31's two-column rule, read with decision 41, gave the parts their values at its own end
already. Only its name was wrong.

| where | the goal now | the goal then |
|---|---|---|
| §3, `viaSrcNarrowed` | `narrow[List[Int64]](?l, ?ints)` | `narrowAndFill[List[Int64]](?l, ?ints)` |
| §4, `whichC`, two clauses | `narrow[Int64](?v, ?n)`, `narrow[String](?v, ?s)` | `narrowAndFill[Int64](?v, ?n)`, `narrowAndFill[String](?v, ?s)` |
| §4, in the text | `narrow[Figure](?q, ?f)` | `narrowAndFill[Figure](?q, ?f)` |
| §5, `intsC` | `narrow[Int64](?v, ?n)` | `narrowAndFill[Int64](?v, ?n)` |
| §8, `withRed` | `narrow[Pair](pair(a: red, b: ?c), ?p)` | `narrowAndFill[Pair](pair(a: red, b: ?c), ?p)` |
| the changes to 077, change 4 | `narrow[X](?x, ?y)` | `narrowAndFill[X](?x, ?y)` |

Two sentences beside them: under `viaSrcNarrowed`, "passes the value through `narrow`, and
`narrow` tests it" becomes "passes the value through `narrowAndFill`, and its `narrow` goal tests
it"; and §10, "Where `narrow` is declared", names `narrowAndFill` and `fillEach` with it.

The type of `?open`: decision 53.

**20. A cut, now that no rule has a fill for its own columns (2026-12-22).** Asked with way A
recommended. The recommendation was taken back, and the user chose way B (at the end of this
point).

*What this point is for.* The draft's §3 has a paragraph on a cut. It rests on a rule that
decision 40 took away. This point asks what stands in its place.

*Draft now* (`060-draft.md` §3, word for word):

> A clause that holds a cut is the exception. There a rule that a goal calls runs its own fill,
> so that the cut comes after the values are listed. Over `rule pair(?l: List[Bool]) :- ?l <=>
> [?, ?]` and `rule firstPair(?l: List[Bool]) :- pair(?l), !`, the goal `firstPair(?l)` answers
> one list, `[true, true]`.

*Why it cannot stay.* "A rule that a goal calls runs its own fill": by item 2 of the rule, no
clause has a `fill` goal for a variable of its own rule head. So there is no fill of the called
rule to run. (`firstPair` itself is not the case any more: `pair` writes its two `?` in its body
only, so item 2 gives `pair` their two `fill` goals, and `pair(?l)` gives whole lists. The case
is a rule whose body gives its typed head variable no value: `anyBool` below.)

*The program.* `docs/measurements/077-review/cut-bool.anthill`, with one rule more, `firstBoolW`:

```anthill
namespace m
  import anthill.prelude.{Bool}
  import anthill.reflect.{SortDomain}

  rule anyBool(?b: Bool) :- true
  rule firstBool(?b: Bool) :- anyBool(?b), !
  rule firstBoolW(?b: Bool) :- anyBool(?b), SortDomain[Bool].fill(?b), !
end
```

Today's build (measured 2026-12-22 for §2.38, `cut-bool-today.txt`): `anyBool(?b)` answers `true`
and `false`, and `firstBool(?b)` answers `true`. Today `anyBool` gives the values itself, so they
are there when the cut runs. `firstBoolW` is new here and was not run. What follows is read from
the rules, and not run.

*What a cut does.* `!` keeps the first answer of the goals written before it, and drops their
other answers. It can drop only answers that those goals give.

*Way A: no exception.* The translation does nothing for a cut. The rule's item 2 stands as
approved. No clause of the three gets a goal: `?b` is in every rule head. The query `firstBool(?b)`
is translated to `firstBool(?b), SortDomain[Bool].fill(?b)`.

| | goal that runs | `?b` after it |
|---|---|---|
| 1 | `anyBool(?b)`: its body is `true` | no value |
| 2 | `!`: it keeps the one answer that is there. No other answer is there to drop | no value |
| 3 | the query's `SortDomain[Bool].fill(?b)` | `true`: the first answer |
| 4 | one more answer is read: the same goal gives the next value | `false`: the second answer |

So `firstBool(?b)` answers `true` and `false`. A program that wants the first value writes the
`fill` goal in front of the cut, as `firstBoolW` does:

| | goal that runs | `?b` after it |
|---|---|---|
| 1 | `anyBool(?b)` | no value |
| 2 | the written `SortDomain[Bool].fill(?b)` | `true` |
| 3 | `!`: it keeps this answer. The written `fill` goal gives no more | `true` |
| 4 | the query's `fill` goal: `?b` has a value, so it does nothing | `true`: the one answer |

*Way B: an exception for a clause that holds a cut.* In such a clause the translation adds a
`fill` goal in front of the cut, for each typed variable that a goal before the cut has. It adds
it for a typed variable of the rule head too. `firstBool` is then translated to the text of
`firstBoolW`, and `firstBool(?b)` answers `true`, as today.

| | way A: no exception | way B: a `fill` goal in front of a cut |
|---|---|---|
| `firstBool(?b)` | `true`, `false` | `true`, as today |
| `firstBoolW(?b)` | `true` | `true` |
| the rule's item 2 | as approved | one sentence more, an exception: a clause that holds a cut gets a `fill` goal for a variable of its own rule head |
| what the program does not write | nothing | a goal that gives values, in the rule's own clause |
| a program written for today's build | `firstBool` answers two values where it answered one, and the load says nothing | answers as today |
| where a `fill` goal stands | at the end of the scope that writes the variable, always | there, and also in front of a cut |

*Recommended: way A.* The reason: the place of a `fill` goal is then given by one thing, the
scope that writes the variable, with no second place. It is what the user said for decision 40,
"rule have no checks and fills for input", and what the user prefers elsewhere: what gives values
is written by the program. Its cost is in the table: a clause as `firstBool`, written for today's
build, changes its answers without a word from the load.

*What the draft's paragraph becomes under way A:*

> **A cut.** A cut keeps the first answer of the goals written before it. It does not limit the
> values that a `fill` goal gives after it. Over `rule anyBool(?b: Bool) :- true` and `rule
> firstBool(?b: Bool) :- anyBool(?b), !`, the query `firstBool(?b)` answers `true` and `false`:
> the query's `fill` goal gives them after the cut. A program that wants the first value writes
> the `fill` goal in front of the cut: `rule firstBoolW(?b: Bool) :- anyBool(?b),
> SortDomain[Bool].fill(?b), !` answers `true`.

Under way A, the sentence of the draft's change 4 to proposal 077, "in a clause holding a cut the
callee runs its `fill`", goes too. The amendment of 2026-12-10 that it kept (077, open question
8) was made for the rule "the caller lists", which is gone.

**The question.** Does a clause that holds a cut get nothing from the translation (way A), or a
`fill` goal in front of the cut (way B)?

*The user (2026-12-22):* "Actually, I'm not sure.   The work of cut is to receive first result."
And, while the answer was written: "This is simple semantics, which is understable."

*The recommendation of way A is taken back.* Under way A the cut does keep the first answer of
`anyBool(?b)`. But that answer is not a value: it is the one answer in which `?b` has no value,
and the two values come after the cut. So for the goal `firstBool(?b)` the cut does none of its
work. Way B is what the user describes. And the user decided the same on 2026-12-10, for proposal
077 (open question 8): "not a clause holding a cut", because the other way "would move the
callee's `fill` past the cut". Point 20 set that decision aside as made for a rule that is gone.
That was wrong: what it protects, that the values are given before the cut, does not depend on
which rule gave them. Way B carries it into the new translation.

*Way B, its rule in full.* In front of each cut of a clause, the translation adds a `fill` goal
for each typed variable that a goal written before that cut has. A typed variable of the rule
head is one of them. A variable that the clause writes only after the cut gets none there. The
goal does nothing for a variable that has a value (decision 39), so a clause whose caller passes
values pays nothing.

| clause | translated under way B | the query answers |
|---|---|---|
| `rule firstBool(?b: Bool) :- anyBool(?b), !` | `anyBool(?b), SortDomain[Bool].fill(?b), !` | `firstBool(?b)`: `true`, as today |
| `rule cutThenBool(?b: Bool) :- !, anyBool(?b)` | as written: no goal before the cut has `?b` | `cutThenBool(?b)`: `true`, `false`, as today |

*What the draft's paragraph becomes under way B:*

> **A cut.** A cut keeps the first answer of the goals written before it. So the values of a
> typed variable that those goals have are given before the cut. In front of each cut, the
> translation adds a `fill` goal for each typed variable that a goal written before the cut has,
> also for a typed variable of the rule head. Over `rule anyBool(?b: Bool) :- true` and `rule
> firstBool(?b: Bool) :- anyBool(?b), !`, the body of `firstBool` is translated to `anyBool(?b),
> SortDomain[Bool].fill(?b), !`, and the query `firstBool(?b)` answers `true`.

And item 2 of the rule gets one sentence after "The translation adds no `fill` goal for a
variable of a rule head: the clause of `p` gets none for `?x`": "The one exception is a clause
that holds a cut (§3)." The first line of the rule, "the translation can add three kinds of
goal", stays: the goal is a `fill` goal.

**The question, as it stands now.** Is it way B, with this rule?

*The user, before the answer was shown (2026-12-22):* "With A,  the work of cut is unclear -- it
is not first result.  But it it is not mean trim something well-defined,  how to use it at all?"

*Answered (2026-12-22):* "yes". Way B. It is decision 45. Applied the same day: the paragraph "A
cut" in the draft's §3, one sentence in item 2 of the rule, the sentence on a cut in the draft's
change 4 to proposal 077, and a paragraph in the chapter's §3.

**21. The paragraph on an operation in §3 of the draft (2026-12-22).** Asked twice: the user
could not read the first wording (below). Answered to the second: "yes". Applied to the draft the
same day. It keeps decision 33. It says its reason again, and it says what a call does while its
variable has no value.

*Draft now* (`060-draft.md` §3, word for word), the paragraph:

> An operation has no fill: it gives its argument no value. So a new variable is not passed to an
> operation. The load refuses the call, and says to write first the goal that gives the value.

and one sentence under the example with `opFirst`:

> In `opFirst`, `?n` is new at the call `inc5(?n)`: no goal before the call gives it a value, so
> the call could only wait.

*Why they cannot stay.* "An operation has no fill" set an operation against a rule, whose fill
gave a new variable its values. No rule has a fill for its columns now (decision 40). And "the
goal that gives the value" is not what the earlier goal does any more: after `colour(?c)` the
variable has its type, and it may still have no value. Its values come from the `fill` goal at
the end of the body.

*The program* (not run; the new rules are not built):

```anthill
namespace m
  import anthill.prelude.{Int64}

  sort Colour
    entity red
    entity green
    entity blue
  end

  operation code(c: Colour) -> Int64 = match c
    case red -> 1
    case green -> 2
    case blue -> 3

  rule colour(?c: Colour) :- true
  rule isRed(?c: Colour) :- ?c <=> red

  rule codes(?n) :- colour(?c), ?n <=> code(?c)
  rule codeOfRed(?n) :- colour(?c), ?n <=> code(?c), isRed(?c)
  rule codesOnly(?n) :- ?n <=> code(?c)
end
```

`codesOnly` is refused at load: `?c` is new at the call `code(?c)` (decision 33). `codes` and
`codeOfRed` load: `colour(?c)` has `?c` at a typed column before the call.

*The query `codes(?n)`.* The body is translated to `colour(?c), ?n <=> code(?c),
SortDomain[Colour].fill(?c)`.

| | goal that runs | after it |
|---|---|---|
| 1 | `colour(?c)`: its body is `true` | `?c` has no value |
| 2 | `?n <=> code(?c)`: `?c` has no value, so the call waits | `?n` has no value |
| 3 | `SortDomain[Colour].fill(?c)` gives `red`. The call that waits runs: `code(red)` | `?n` is `1`: the first answer |
| 4 | one more answer is read: the `fill` goal gives `green`, and the call runs with it | `2`: the second answer |
| 5 | one more answer is read: `blue` | `3`: the third answer. Then the search ends |

An operation called with a variable that has no value waits today too (measured 2026-12-21,
§2.29, point 4, step 1). What is new is only which goal ends the wait: the `fill` goal at the end
of the body, where today `colour` gave the value before the call was reached.

*The query `codeOfRed(?n)`.* The body is translated to `colour(?c), ?n <=> code(?c), isRed(?c),
SortDomain[Colour].fill(?c)`.

| | goal that runs | after it |
|---|---|---|
| 1 | `colour(?c)` | `?c` has no value |
| 2 | `?n <=> code(?c)`: the call waits | `?n` has no value |
| 3 | `isRed(?c)` gives `red`. The call that waits runs: `code(red)` | `?n` is `1` |
| 4 | the `fill` goal: `?c` has a value, so it does nothing | the one answer: `1` |

`code` is called once. This is why no `fill` goal is put in front of a call of an operation, as
one is put in front of a cut: there it would give each of the three colours, `code` would be
called three times, and `isRed` would drop two of them. For a list it would give values without
end (§1 of the draft, "Why a `fill` goal stands at the end"). A cut cannot wait. A call can.

*New*, the paragraph:

> **A new variable is not an argument of an operation.** This holds for every operation. An
> operation computes its result from the values of its arguments, and a new variable has no
> value. A typed column of a rule is different: it takes a new variable, and gives it its type.
> So the load refuses a call of an operation with a new variable, and says to write first a goal
> that has the variable at a typed column of a rule.
>
> If a typed variable has no value when a call of an operation is reached, the call waits. It
> runs when a goal of the body gives the variable a value, or when the `fill` goal at the end of
> the body does. Over `rule colour(?c: Colour) :- true` and `operation code(c: Colour) -> Int64`,
> the body of `rule codes(?n) :- colour(?c), ?n <=> code(?c)` is translated to `colour(?c), ?n
> <=> code(?c), SortDomain[Colour].fill(?c)`. The call `code(?c)` waits for `?c`. The `fill` goal
> gives `?c` the value `red`, and the call runs with `red`. Each time one more answer is read,
> the call runs with the next colour.

and the sentence under the example:

> In `opFirst`, `?n` is new at the call `inc5(?n)`: no goal before the call has `?n` at a typed
> column of a rule.

*The user, to the first wording (2026-12-22):* "What operation ?  Any operation ?  How operation
can 'have'. fill ?" Any operation: everything declared with `operation`. It cannot have a fill.
"An operation has no fill" is the old sentence. It said in short that the old translation gave
every typed rule a `fill` goal for the columns of its own head, and gave a call of an operation
nothing of the kind. The new paragraph does not use the phrase. Its first wording said only "A
new variable is not passed to an operation", with no word on which operation or why. The "New"
above is the second wording: it says "every operation", and the reason in plain words.

*Decision 33 is kept, and one of its grounds is gone. Noted, and not asked again.* Decision 33
was made over `opFirst`, where today's build calls `inc5` with `"junk"`: two goals wait for `?n`,
and the call runs before the test of `ownI`'s column (§2.29, point 4). In the new translation
`narrow` tests the value before `?n` gets it, so the call would never run with `"junk"`. What the
decision gives now is an order in the text: the goal that gives a variable its type is written
before the operation that needs its value.

**22. A new variable at a column to which the clauses of a rule give different types
(2026-12-22).** Asked with two ways. The user asked why `narrow` does not do it, and it does, in
front of the goal: way B was dropped, and the user approved the sentence of way A (at the end of
this point).

*What this point is for.* §3 of the draft is rewritten. The next place is one sentence of §4. It
rests on a fill that each clause had for its own columns, and decision 40 took that fill away.
This point asks what stands in its place.

*Draft now* (`060-draft.md` §4, word for word):

> A goal gets its answers from the clauses that apply. An argument that is a new variable with no
> type (§3) is matched with every clause, and each clause's fill gives it values of its own type.

and the last row of the table under it, over `rule p(?x: Int64, ?y: String) :- ?y <=> "Int"` and
`rule p(?x: String, ?y: String) :- ?y <=> "String"`:

> | `p(?x, ?y)` | `"Int"` and `"String"` | both: `?x` is new and has no type |

The sentence is also the last sentence of decision 11, the one part of that decision which
decision 17 left standing. It was Claude's reading, and the user has not approved §4.

*Why it cannot stay.* "Each clause's fill": no clause has a `fill` goal for a variable of its own
rule head (item 2 of the rule). The `fill` goal of a new variable stands at the end of the body,
or the query, that writes the variable, and it is the `fill` of the variable's type. Here the
variable has no one type: one clause writes `Int64` at its column, and the other writes `String`.
So no `fill` goal can be written for it.

With `Int64` and `String` the answers do not show it, because their `fill` gives no values. With
two types that have few values they do.

*The program* (not run: the new rules are not built).

```anthill
namespace m
  import anthill.prelude.{Bool}

  sort Colour
    entity red
    entity green
    entity blue
  end

  rule item(?x: Colour) :- true      -- clause 1
  rule item(?x: Bool) :- true        -- clause 2

  rule colourItem(?x: Colour) :- item(?x)
  rule boolItem(?x: Bool) :- item(?x)
end
```

When the program is loaded, the translation adds no goal to any of the four clauses: each `?x` is
a typed variable of its rule head. In `colourItem`, the argument of the goal `item(?x)` is a
`Colour`. Clause 1 applies. Clause 2 does not apply: no `Colour` is a `Bool`. In `boolItem`,
clause 2 applies and clause 1 does not.

*What the approved rule gives, if nothing is added.* The query `item(?x)` loads. `?x` is new, so
both clauses apply. The translation adds no `fill` goal to the query, because `?x` has no one
type. When the query is answered, each clause gives one answer, and `?x` has no value in either.
The five values are lost, and the load says nothing. This is why the place needs a rule.

*Way A: the load refuses the goal.* A new variable gets its type from the column. If the clauses
that apply write different types at that column, the variable has no one type, and the load
refuses the rule or the query that has the goal. The program gives the variable its type: it
writes the goal in a rule whose head has the variable at that type, as `colourItem` and
`boolItem` do.

| query | translated | answers |
|---|---|---|
| `item(?x)` | refused at load: clause 1 writes `Colour` at the column of `?x`, and clause 2 writes `Bool` | none |
| `colourItem(?x)` | `colourItem(?x), SortDomain[Colour].fill(?x)` | `red`, `green`, `blue` |
| `boolItem(?x)` | `boolItem(?x), SortDomain[Bool].fill(?x)` | `true`, `false` |

*Way B: the translation writes the body once for each type.* Where the clauses that apply write
different types at the column of a new variable, the translation writes the body, or the query,
once for each of those types. In each copy the variable has that one type, the goal reaches only
the clauses at that type, and the copy has its own `fill` goal at its end. The query `item(?x)`
is translated to two queries, and it gets the answers of both:

```anthill
colourItem(?x), SortDomain[Colour].fill(?x)      -- red, green, blue
boolItem(?x), SortDomain[Bool].fill(?x)          -- true, false
```

This is what the load makes of the query. It is not a program to write. The two rules stand in
for the goal `item(?x)` written at `Colour` and at `Bool` (§6 of the draft).

A body with two such variables is written four times. Each copy is typed on its own: a later
goal of the body may be right in one copy and refused in another.

| | way A: refused at load | way B: one copy for each type |
|---|---|---|
| `item(?x)` | refused at load | `red`, `green`, `blue`, `true`, `false` |
| `colourItem(?x)` | `red`, `green`, `blue` | the same |
| `boolItem(?x)` | `true`, `false` | the same |
| the type of `?x` after the goal | one type, known at load | one type in each copy |
| what the load makes and the program does not write | nothing | the copies of the body |
| a query over every clause of `item` | the program writes one rule for each type, and asks each | one goal |

*Weighed, and not offered.*

1. Each clause of such a rule keeps a `fill` goal for that column. Then the called rule gives
   values before the later goals of its caller run. That is the fill in the called rule, which
   decision 40 took away (§1 of the draft, "Why a `fill` goal stands at the end"). And `?x` still
   has no one type after the goal.
2. The goal loads, and `?x` has no type and no `fill` goal. That is "what the approved rule
   gives, if nothing is added": the values are lost, and the load says nothing.

*Recommended: way A.* The reason: a variable's type is decided at load (item 7 of the rule,
approved), and where the load cannot find one type, it refuses the clause and the program writes
a clause for each type. That is decision 17, in the user's words for a value: "So, this will be
compile-time error, can't infer type for ?v for call p(?v,?y) when calling typed rule". Way A is
the same rule for a variable that has no value yet. Way B has the translation write what decision
17 left to the program. The cost of way A is the last row of the table: no one goal asks every
clause of `item`.

*What the draft's §4 becomes under way A.* The sentence:

> A goal gets its answers from the clauses that apply. A new variable (§3) has no type before the
> goal, so it excludes no clause: the other arguments of the goal decide which clauses apply. The
> variable gets its type from the column (§3). If the clauses that apply write different types at
> that column, the variable has no one type, and the load refuses the rule or the query that has
> the goal. The program gives the variable its type: it writes the goal in a rule whose head has
> the variable at that type.

The row of the table:

> | `p(?x, ?y)`, where `?x` is new | refused at load | clause 1 writes `Int64` at the column of `?x`, and clause 2 writes `String` |

And under the table, the two rules that say the type:

> ```anthill
> rule pInt(?x: Int64, ?y: String) :- p(?x, ?y)       -- loads: clause 1 applies
> rule pStr(?x: String, ?y: String) :- p(?x, ?y)      -- loads: clause 2 applies
> ```
>
> `pInt(?x, ?y)` answers `"Int"`, and `pStr(?x, ?y)` answers `"String"`.

*Not said by this point.* A column at which one clause writes a type and another clause writes
none. It is an open point of its own.

**The question.** Is it way A, so that §4 reads as the new text?

*The user (2026-12-22):* "Ohh,  interesting questions.   I can'tinderstand why write a body.
Exists general rules for call of untyped goals from typed via narrow.  Why this not work?"

*The answer: it works, where `narrow` stands in front of the goal. It does not work behind the
goal.* The text above showed way A with two helper rules, `colourItem` and `boolItem`, and that
hid the general rule. Under way A the program writes `narrow`, as it does wherever a variable
with no type goes to a typed column. Read from the rules, not run.

*In front of the goal.* One rule, with a clause for each type:

```anthill
namespace m
  import anthill.prelude.{Bool}

  sort Colour
    entity red
    entity green
    entity blue
  end

  rule item(?x: Colour) :- true      -- clause 1
  rule item(?x: Bool) :- true        -- clause 2

  rule itemAny(?v) :- narrowAndFill[Colour](?v, ?c), item(?c)
  rule itemAny(?v) :- narrowAndFill[Bool](?v, ?b), item(?b)
end
```

What the load makes of the two clauses of `itemAny`. It is not a program to write:

```anthill
  rule itemAny(?v) :- narrowAndFill[Colour](?v, ?c), item(?c), SortDomain[Colour].fill(?c)
  rule itemAny(?v) :- narrowAndFill[Bool](?v, ?b), item(?b), SortDomain[Bool].fill(?b)
```

| goal that the translation adds | item | why |
|---|---|---|
| `SortDomain[Colour].fill(?c)` at the end of the first clause | 2 | `?c` is written in the body only, and it stands at the typed column of `narrowAndFill[Colour]` |
| `SortDomain[Bool].fill(?b)` at the end of the second clause | 2 | the same, at `Bool` |

In the first clause `?c` is a `Colour` before the goal `item(?c)`. So at load, clause 1 of `item`
applies to that goal, and clause 2 does not. The query `itemAny(?v)` gets no `fill` goal: `?v`
stands at a column with no type.

| | goal that runs, when `itemAny(?v)` is answered | after it |
|---|---|---|
| 1 | first clause, `narrowAndFill[Colour](?v, ?c)`: `?v` has no value, so the goal tests nothing and lists nothing. `?c` and `?v` are now one variable | it has no value |
| 2 | `item(?c)`, clause 1 of `item`: its body is `true` | it holds; `?c` has no value |
| 3 | `SortDomain[Colour].fill(?c)`, the goal that the translation added at the end of the body: `?c` has no value, so it gets the first value | the first answer: `red` |
| 4 | one more answer is read, twice: the same `fill` goal gives the next value | `green`, `blue` |
| 5 | second clause, in the same way at `Bool` | `true`, `false` |

(Corrected 2026-12-23. The first version of steps 1, 3 and 4 had `?c` get its values at the
`narrowAndFill` goal. That was against §2.45, point 13: when the first argument has no value,
`narrow` lists nothing, and the variable gets its values from its own `fill` goal. The answers
are the same. Point 23.)

`itemAny(?v)` answers `red`, `green`, `blue`, `true`, `false`. One goal asks every clause of
`item`. **So the last row of the table of the two ways was wrong**: under way A a query over every
clause is one goal too, `itemAny(?v)`. And way B is the translation writing these two clauses
itself: it is not needed.

*`narrow` written after the goal.* The user (2026-12-23): "I stop understand after 'behind the
gial: it does not work'". The first version of this block supposed that the load let the goal
`item(?x)` through with `?x` at no type, and showed a run with wrong answers. The supposition was
not needed, and it is taken back. The program that it showed is refused at load, by a rule that
is approved:

| rule | when the program is loaded |
|---|---|
| `rule itemAny(?v) :- narrowAndFill[Colour](?v, ?c), item(?c)` | loads. `?c` is a `Colour` when the goal `item(?c)` is reached |
| `rule colours(?c: Colour) :- item(?x), narrowAndFill[Colour](?x, ?c)` | refused. `?x` stands at the first column of `narrowAndFill`, which has no type. So `?x` has no proof, and it may not stand at the typed column of `item` |

The rule is §3 of the draft, "A variable at an untyped column has no proof" (decision 28): the
variable has no proof "wherever that goal is written: before the typed position or after it", and
"even where another goal has it at a typed column". The refusal does not depend on `item` having
two clauses.

So this point decides one case only: a goal `item(?x)` where `?x` is new and stands at no other
column. The query `item(?x)` is such a goal.

*The bridge (decision 19).* `itemAny` is the bridge of §2.14 over `item`, written by hand under
the rules as they stand now: `narrowAndFill` in place of the written check of that section
(decision 35). The user's `untype(p)(?v, ?y)` is this rule built by the load from the clauses of
`p`. It stays a proposal of its own, later.

*What the draft's §4 becomes under way A, second wording.* The sentence:

> A goal gets its answers from the clauses that apply. A new variable (§3) has no type before the
> goal, so it excludes no clause. It gets its type from the column. If the clauses that apply
> write different types at that column, the variable has no one type, and the load refuses the
> rule or the query that has the goal. The program then writes a clause for each type, and in
> each it passes the variable through `narrowAndFill` in front of the goal.

The row of the table:

> | `p(?x, ?y)`, where `?x` is new | refused at load | both, and they write `Int64` and `String` at the column of `?x` |

And after "Case 3, first example", one more example:

> **A new variable at clauses of different types.**
>
> ```anthill
> rule pBoth(?y: String) :- p(?x, ?y)                                      -- refused at load
>
> rule pAny(?v, ?y: String) :- narrowAndFill[Int64](?v, ?n), p(?n, ?y)
> rule pAny(?v, ?y: String) :- narrowAndFill[String](?v, ?s), p(?s, ?y)
> ```
>
> In `pBoth`, `?x` is new, and the two clauses of `p` write `Int64` and `String` at its column.
> In the first clause of `pAny`, `?n` is an `Int64` before the goal, so clause 1 of `p` applies.
> In the second, `?s` is a `String`, and clause 2 applies. `pAny(?v, ?y)` answers `"Int"` and
> `"String"`, and `pAny(5, ?y)` answers `"Int"`.

And one sentence in §3, in the paragraph on `narrow`, after "`?open` gets the list of the parts of
the value that have no value, each with the `SortDomain` of its type.":

> If `?x` has no value at all, there is nothing to test, and `?y` is itself the one part with no
> value.

**That sentence is wrong, and it is taken back (2026-12-23).** It was written as Claude's reading
of the rule of `narrow`, without a look at the record. The record has the case, §2.45, point 13:
"When `?x` has no value at all. Nothing is written down". The right sentence is point 23.

**The question, as it stands now (2026-12-23).** One piece at a time. First the sentence of §4
and the row of its table: shall they read as this second wording? The example `pAny` and the one
sentence of §3 on a variable that has no value are asked after it, each on its own.

*The user, while the answer was written (2026-12-23):* "It is the same progam or different?" A
different program: the same `Colour` and the same two clauses of `item`, and another last rule,
`colours` in place of `itemAny`. The text had not said so.

*Answered (2026-12-23):* "Ok", to "shall this sentence of §4 read as the new text?" Way A. It is
decision 46. Applied the same day: the sentence of the draft's §4, and the row of its table for
`p(?x, ?y)`, which follows from the sentence. The example `pAny` and the sentence of §3 are not
applied: each is asked on its own.

**23. `narrow`, where its first argument has no value (2026-12-23).** Answered: "ok". Applied
to the draft the same day: three sentences in the paragraph on `narrow` in §3. The paragraph is
split in two after them, and no other sentence of it is changed.

*What this point is for.* The sentence of §4 that the user approved (point 22) has the program
pass a variable through `narrowAndFill` in front of a goal. That variable may have no value. The
paragraph on `narrow` says what the goal does with a value, and not what it does with a variable
that has none.

*It is not a new decision.* §2.45, point 13, says the case: "When `?x` has no value at all.
Nothing is written down, in N1 and in N2. After `?y <=> ?x` the two are one variable. `?y` is
listed by its own fill, at the end of the scope that owns it. The user (point 1): 'typer will
insert fill at the end of rule where ?y was introduced'." Point 16 of §2.45 says it again. Point
22 first announced the opposite sentence, and that is taken back there.

*Draft now* (`060-draft.md` §3, the paragraph on `narrow`, word for word):

> The goal tests the value of `?x` with the check of `A`. If the value is not an `A`, the goal
> has no answer. If it is, `?y` gets the value. `?open` gets the list of the parts of the value
> that have no value, each with the `SortDomain` of its type.

*New:* the same four sentences, and after them:

> If `?x` has no value, the goal tests nothing, and `?open` is empty. `?y` and `?x` are then one
> variable, and a value that it gets later is tested when it is there. `?y` gets the values of
> `A` from its own `fill` goal, as any typed variable does (item 2 of the rule).

*Why:* without it, the text does not say where the values come from in `itemAny(?v)`.

*The program* (point 22's; not run: the new rules are not built).

```anthill
namespace m
  import anthill.prelude.{Bool}

  sort Colour
    entity red
    entity green
    entity blue
  end

  rule item(?x: Colour) :- true      -- clause 1
  rule item(?x: Bool) :- true        -- clause 2

  rule itemAny(?v) :- narrowAndFill[Colour](?v, ?c), item(?c)
  rule itemAny(?v) :- narrowAndFill[Bool](?v, ?b), item(?b)
end
```

What the load makes of the two clauses of `itemAny`. It is not a program to write:

```anthill
  rule itemAny(?v) :- narrowAndFill[Colour](?v, ?c), item(?c), SortDomain[Colour].fill(?c)
  rule itemAny(?v) :- narrowAndFill[Bool](?v, ?b), item(?b), SortDomain[Bool].fill(?b)
```

| | goal that runs, when `itemAny(?v)` is answered | after it |
|---|---|---|
| 1 | first clause, `narrowAndFill[Colour](?v, ?c)`: `?v` has no value, so the goal tests nothing and lists nothing. `?c` and `?v` are now one variable | it has no value |
| 2 | `item(?c)`, clause 1 of `item`: its body is `true` | it holds; `?c` has no value |
| 3 | `SortDomain[Colour].fill(?c)`, the goal that the translation added at the end of the body | `red`: the first answer. Then `green`, `blue`, as more answers are read |
| 4 | second clause, in the same way at `Bool` | `true`, `false` |

With a value: `itemAny(red)` answers once, from the first clause. In step 1 the goal tests `red`
with the check of `Colour`, and it holds. In the second clause the goal tests `red` with the
check of `Bool`, and it has no answer.

*Why the values come at the end of the body, and not at the `narrowAndFill` goal.* A later goal
of the body may give the value first. Over `rule isRed(?c: Colour) :- ?c <=> red`, the body
`narrowAndFill[Colour](?v, ?c), item(?c), isRed(?c)` gives one answer in one step: `isRed` gives
`red`, and the `fill` goal at the end does nothing. It is the reason of §1 of the draft, "Why a
`fill` goal stands at the end".

**The question.** Shall the paragraph on `narrow` in §3 get these three sentences?

**24. The example for the sentence of point 22, in §4 of the draft (2026-12-23).** Answered:
"ok". Applied to the draft the same day.

*What this point is for.* The sentence that the user approved says: "The program then writes a
clause for each type, and in each it passes the variable through `narrowAndFill` in front of the
goal." §4 has no example of it. The table above the place has the row that the sentence gave,
`p(?x, ?y)`, "refused at load".

*Draft now* (`060-draft.md` §4): the table of the three goals is followed at once by "**Case 3,
first example: the argument has no type.**". Nothing stands between them.

*New*, between the table and "Case 3, first example":

> The last row is the rule `pBoth`. The program writes `pAny` in its place:
>
> ```anthill
> rule pBoth(?y: String) :- p(?x, ?y)                                      -- refused at load
>
> rule pAny(?v, ?y: String) :- narrowAndFill[Int64](?v, ?n), p(?n, ?y)     -- loads
> rule pAny(?v, ?y: String) :- narrowAndFill[String](?v, ?s), p(?s, ?y)    -- loads
> ```
>
> In `pBoth`, `?x` is new, and the two clauses of `p` write `Int64` and `String` at its column.
> In the first clause of `pAny`, `?n` is an `Int64` before the goal `p(?n, ?y)`, so clause 1 of
> `p` applies there. In the second clause, `?s` is a `String`, and clause 2 applies. `pAny(?v,
> ?y)` answers `"Int"` and `"String"`, and `pAny(5, ?y)` answers `"Int"`.

*The whole program* (not run: the new rules are not built).

```anthill
namespace m
  import anthill.prelude.{Int64, String}

  rule p(?x: Int64, ?y: String) :- ?y <=> "Int"         -- clause 1
  rule p(?x: String, ?y: String) :- ?y <=> "String"     -- clause 2

  rule pAny(?v, ?y: String) :- narrowAndFill[Int64](?v, ?n), p(?n, ?y)
  rule pAny(?v, ?y: String) :- narrowAndFill[String](?v, ?s), p(?s, ?y)
end
```

The program shows no import for `narrowAndFill`: the namespace that declares it is not chosen
(draft §10, point 5). The same holds for the program of points 22 and 23.

What the load makes of the two clauses of `pAny`. It is not a program to write:

```anthill
  rule pAny(?v, ?y) :- narrowAndFill[Int64](?v, ?n), p(?n, ?y), SortDomain[Int64].fill(?n)
  rule pAny(?v, ?y) :- narrowAndFill[String](?v, ?s), p(?s, ?y), SortDomain[String].fill(?s)
```

| goal that the translation adds | item | why |
|---|---|---|
| `SortDomain[Int64].fill(?n)` at the end of the first clause | 2 | `?n` is written in the body only, and it stands at the typed column of `narrowAndFill[Int64]` |
| `SortDomain[String].fill(?s)` at the end of the second clause | 2 | the same, at `String` |

| query | translated | what runs | answers |
|---|---|---|---|
| `pAny(?v, ?y)` | `pAny(?v, ?y), SortDomain[String].fill(?y)` | first clause: `narrowAndFill` tests nothing, because `?v` has no value. Clause 1 of `p` gives `?y` the value `"Int"`. The `fill` goal of `Int64` gives no values and leaves `?n` with no value (§1 of the draft). Second clause: the same at `String` | `"Int"`, `"String"` |
| `pAny(5, ?y)` | `pAny(5, ?y), SortDomain[String].fill(?y)` | first clause: `narrowAndFill` tests `5` with the check of `Int64`, and it holds. Second clause: it tests `5` with the check of `String`, and the goal has no answer | `"Int"` |
| `pAny("a", ?y)` | the same | first clause: no answer. Second clause: `"a"` is a `String` | `"String"` |

The query's own `fill` goal is for `?y`: both clauses of `pAny` write `String` at its column. It
does nothing, because `?y` has a value. The query gets no `fill` goal for `?v`: its column has no
type.

*Why this example and not `itemAny`.* §4 of the draft already has `p`, with its two clauses and
its table. `pAny` is the same pattern as `whichC` of "Case 3, first example", without the goal
`seed(?v)`.

**The question.** Shall §4 get this example, between the table and "Case 3, first example"?

**25. §5 to §8 of the draft, and §9, "What was weighed" (2026-12-23).** Answered: "ok". Applied
to the draft the same day. The five new bullets stand in front of the bullet on an operation,
which follows the bullet "A typed column of the clause that a goal of its body has at an untyped
column", as asked.

*§5 to §8: no change.* Read again against decisions 39 to 46. No sentence there gives a rule a
fill for its own column, or has a test in front of a body. The answers that the sections state
(`intsC(?v)` and `seedInt(?v)` answer `5`; `isPair(?p)` answers six pairs; `withRed(?c)` answers
`green` and `blue`) are the same under the new translation. Read from the rules, not run.

*§9: three things.* §9 is the list of what was weighed and what was decided. It states no new
rule: each bullet below records a decision that is made.

*1. Two references.* The bullets "When a value that nothing proves is tested" and "Which values a
typed column tests" end "Decided: before (§1)" and "Decided: only that (§1)". §1 is rewritten and
the two rules stand in item 1 of the rule now. *New:* "(the rule, item 1)" in both.

*2. The bullet on an operation.*

*Draft now* (word for word):

> - **An operation called with a new variable: refused at load, or a rule about the order in which
>   waiting goals run.** Decided: refused (§3). Whether a clause is sound is then decided at load,
>   and a typed rule around the call does what the refused clause wanted.

*New:*

> - **An operation called with a new variable: refused at load, or a rule about the order in which
>   waiting goals run.** Decided: refused (§3). An operation computes its result from the values
>   of its arguments, so its parameter takes no new variable. The goal that gives the variable its
>   type is written before the call, and a typed rule around the call does what the refused clause
>   wanted.

*Why:* "whether a clause is sound" was the reason while a call could run with a value that was
not tested yet (§2.29, point 4). In this proposal a value is tested before the typed variable
gets it, so that reason is gone. The reason of the paragraph that the user approved (point 21)
is the one that holds.

*3. Five bullets more*, for decisions 39 to 46. *Draft now:* none of them. *New*, after the
bullet "A typed column of the clause that a goal of its body has at an untyped column":

> - **Where a typed variable gets its values: in the rule that is called, or at the end of the body
>   or the query that writes the variable.** Decided: at the end (the rule, item 2). A goal of the
>   body may then give the value first. A rule that is called gives no values that its caller
>   would drop, and for a list type those values have no end.
> - **A `fill` goal and a variable that has a value: the goal goes through the value, or does
>   nothing.** Decided: nothing. A value that a typed variable has is proven, or was tested before
>   the variable got it (the rule, item 1).
> - **The parts with no value, in a value that comes from an untyped rule: a hidden list, or an
>   argument that the program writes.** Decided: an argument, the third column of `narrow`, and
>   `fillEach` is a rule of the library (§3). The program then says where the parts get their
>   values, and `narrow` is passed to a rule as any rule is.
> - **A cut: no goal added, or a `fill` goal in front of it.** Decided: a `fill` goal in front
>   (§3). A cut is there to keep the first answer. Without that goal, the first answer would have a
>   variable with no value.
> - **A new variable at clauses of different types: each clause gives the values of its own type,
>   the translation writes the body once for each type, or the load refuses.** Decided: refused
>   (§4). The program writes a clause for each type, with `narrowAndFill` in front of the goal. So
>   every variable has one type, known at load.

Where each comes from: decision 40 (the first), decision 39 (the second), decisions 41 to 43 (the
third), decision 45 (the fourth), decision 46 (the fifth).

**The question.** Shall §9 read so: the two references, the bullet on an operation, and the five
bullets more?

**26. §10 of the draft, "Not decided" (2026-12-23).** The user answered its items 6 and 7, one
at a time (at the end of this point, and point 28). Applied to the draft the same day: item 4
reworded; the item on `|` left out, because it is decided (decision 47); the item on a variable
that no answer holds in the wording of point 28; and the three other open points as items 7, 8
and 9, each with its rule shown. The user did not speak of item 4 and of those three. This was
told to the user with the application.

*What this point is for.* §10 lists what the proposal leaves open. One of its items speaks of a
written check, which proves nothing since decision 35. And five things were noted as open while
the sections were rewritten, each "noted, and not asked". They are listed here as not decided.
None of them is decided by this point: the question is only whether §10 lists them so.

*1. Item 4, the bridge.*

*Draft now* (word for word):

> 4. **An explicit bridge from an untyped value to a typed rule.** A later proposal. One goal
>    stands for a check and a call for each variant of the rule: `seed(?v), untype(p)(?v, ?y)`, or
>    `bridge(p, ?v, ?y)`, in place of §4's two clauses of `whichC` (`060-rewrite.md` §2.14).

*New:*

> 4. **An explicit bridge from untyped code to a typed rule.** A later proposal. One goal stands
>    for the clauses that the program writes by hand in §4, one for each type at which the rule
>    has a clause: `untype(p)(?v, ?y)`, or `bridge(p, ?v, ?y)`, in place of the two clauses of
>    `pAny` (`060-rewrite.md` §2.14).

*Why:* "a check and a call" was the bridge written by hand before decision 35. It is written with
`narrowAndFill` now, and §4 has it as `pAny` (decision 46).

*2. Five items more.* *Draft now:* none of them. *New*, after item 5:

> 6. **A variable that only one side of `|` writes.** In `rule orTrue() :- (anyList(?m) | true)`,
>    over §1's `anyList`, only the left side writes `?m`. Not decided: whether its `fill` goal
>    stands at the end of that side, or at the end of the body. At the end of the body, the right
>    side leaves `?m` with no value, and the `fill` goal gives it lists without end
>    (`060-rewrite.md` §2.46, point 5).
> 7. **A variable that only its own clause reads.** In `rule hasList() :- anyList(?m)`, one list
>    is enough to say that `hasList()` holds. By item 2 of the rule the `fill` goal gives every
>    list, and `hasList()` answers `true` once for each. Not decided: whether one value is enough
>    there (`060-rewrite.md` §2.43, point 5).
> 8. **A rule that an operation reads.** `colour.takeN(2)` reads two answers of the rule `colour`.
>    Item 2 says where a clause and a query get a `fill` goal. It does not say where such a
>    reading gets one. Not decided (`060-rewrite.md` §2.48, point 17).
> 9. **A column at which one clause writes a type and another writes none.** Over `rule u(?x:
>    Colour) :- true` and `rule u(?x) :- palette(?x)`, a new variable in the goal `u(?x)` gets a
>    type from the first clause and none from the second. Not decided: whether the load refuses
>    the goal, as it does where two clauses write different types (§4).
> 10. **The type of the third column of `narrow`.** The column holds the list of the parts with no
>    value, each with its `SortDomain`. The type has no name yet. A program writes a variable
>    there, and item 2 gives a typed variable of a body a `fill` goal, so the `fill` of that type
>    gives no values (`060-rewrite.md` §2.48, point 19).

*Where each was noted.* Item 6: measured by hand on 2026-12-22, `orEndW()` answers `true` and
the search does not end, `orSideW()` answers `true` and the search ends (§2.46, point 5). Item 7:
"'One value is enough' is a point of its own: it takes away answers that repeat, and no answer
that differs" (§2.43, point 5). Items 8, 9 and 10: noted in points 17, 22 and 19 of this section.

*Looked at, and not listed.* Whether the value that a written `SortDomain[T].fill(?x)` goal gives
is proven. It is no open point: `fill` is declared with an untyped column (proposal 077, "`rule
fill(?x)`, body-less, untyped"), so by §3 of the draft a variable that stands there has no proof,
as with a written check (decision 35).

**The question.** Shall §10 read so: item 4 reworded, and items 6 to 10 added as not decided?

*The user (2026-12-23), on item 6:* "6 - at the end of scope.  If variable scope only inside |,
than at the end of it's conjuction segement". Item 6 is decided: decision 47. It leaves §10. Its
text for the rule is point 27.

*The user, on item 7:* "7 - unclear example.  anyList is typed or not ?" It is typed. The item
said "over §1's `anyList`" and did not show the rule. The whole program (not run: the new rules
are not built):

```anthill
namespace m
  import anthill.prelude.{List, Bool}

  rule anyList(?l: List[Bool]) :- true
  rule hasList() :- anyList(?m)
end
```

What the load makes of `hasList`. It is not a program to write:

```anthill
  rule hasList() :- anyList(?m), SortDomain[List[Bool]].fill(?m)
```

| goal that the translation adds | item | why |
|---|---|---|
| `SortDomain[List[Bool]].fill(?m)` at the end of `hasList` | 2 | `?m` is written in the body only, and it stands at `anyList`'s typed column |

| | goal that runs, when `hasList()` is answered | after it |
|---|---|---|
| 1 | `anyList(?m)`: its body is `true` | `?m` has no value |
| 2 | `SortDomain[List[Bool]].fill(?m)` gives the first list, `[]` | the first answer: `true` |
| 3 | one more answer is read: the goal gives `[true]` | `true` again |
| 4 | one more answer is read: `[false]` | `true` again, and so on without end |

*What is open.* `?m` is in no answer of `hasList()`: the rule head has no variable. One list is
enough to know that `hasList()` holds. The other answers repeat the first. It matters where a
later goal fails: in a body `hasList(), other()`, if `other()` has no answer, the search goes back
into `hasList()` for the next list, without end.

*Why it is not a small rule.* "One value is enough" does not hold for every variable that the
rule head does not write. In `rule wrap(?l: List[List[Bool]]) :- ?l <=> [?e]`, `?e` is written in
the body only, and it is a part of the value of `?l`. Every value of `?e` gives another answer of
`wrap(?l)`. So the rule needs to know whether a value of the rule head holds the variable, and
that is not worked out (§2.43, points 5 and 6).

*The item for §10, second wording* (it shows the rule):

> 6. **A variable that only its own clause reads.** Over `rule anyList(?l: List[Bool]) :- true`,
>    the body of `rule hasList() :- anyList(?m)` is translated to `anyList(?m),
>    SortDomain[List[Bool]].fill(?m)`. One list is enough to say that `hasList()` holds. The
>    `fill` goal gives every list, so `hasList()` answers `true` once for each, without end. Not
>    decided: when one value is enough (`060-rewrite.md` §2.43, point 5).

It is item 6 now, because the item on `|` is gone from the list. The items that follow are 7, 8
and 9.

*The user, to the example written out (2026-12-23):* "show full example, then will possible to
think", and then: "I don't see narroe". There is no `narrow` in the example, and none is added.
`narrow` is added only where a typed variable gets a value from an untyped column, and the
example has no untyped column. `?m` is a new variable at `anyList`'s typed column, so the column
gives it its type (§3 of the draft, the paragraph on a new variable), and item 2 adds its `fill`
goal. It is the case of `hasRed` in the example under the rule: `rule hasRed() :- colour(?c),
isRed(?c)` is translated to `colour(?c), isRed(?c), SortDomain[Colour].fill(?c)`.

| the goal with a new variable | what gives the variable its type |
|---|---|
| `anyList(?m)`: `anyList` has one clause, at `List[Bool]` | the column. `?m` is a `List[Bool]`, and no `narrow` is written |
| `item(?x)` of point 22: the clauses of `item` write `Colour` and `Bool` | nothing: the goal is refused at load. The program writes `narrowAndFill[Colour](?v, ?c), item(?c)` (decision 46) |

A rule head with no typed variable, as `hasList()`, does not make the body untyped: a variable of
the body has a type or has none by the columns at which it stands.

**27. A side of `|` is a scope: the text for decision 47 (2026-12-23).** Answered: "ok". Applied
the same day: the sentence in item 2 of the rule, the paragraph in §1, the bullet in §9, and a
paragraph in the chapter's §3. The reading for a variable that two sides write was shown with the
question, and is in the sentence.

*Decided* (decision 47; the user: "6 - at the end of scope.  If variable scope only inside |,
than at the end of it's conjuction segement"): the `fill` goal of a variable stands at the end of
the variable's scope, and a side of `|` is the scope of a variable that is written only there.

*Draft now*, item 2 of the rule (word for word, its first two sentences):

> For each variable `?b` that a clause writes in its body and not in its rule head, and that has a
> type `B`, the translation adds the goal `SortDomain[B].fill(?b)` at the end of that body. For a
> query, it adds the goal at the end of the query.

*New:* the same two sentences, and after them:

> If the body writes `?b` only inside a `|`, each side that writes `?b` is a body of its own for
> it: the goal stands at the end of that side (§1).

And in §1, after the paragraph "Why a `fill` goal stands at the end":

> **A side of `|`.** Over `rule anyList(?l: List[Bool]) :- true` and `rule isOne(?l: List[Bool])
> :- ?l <=> [true]`, the body of `rule orTrue() :- (anyList(?m) & isOne(?m) | true)` is translated
> to `(anyList(?m) & isOne(?m) & SortDomain[List[Bool]].fill(?m) | true)`. Only the left side
> writes `?m`, so the goal stands at its end. `orTrue()` answers `true`, and the search ends.
> With the goal at the end of the whole body, the right side would leave `?m` with no value, and
> the goal would give it lists without end.

*Why:* §2.46, point 5, measured by hand on 2026-12-22 with the goals written out: with the `fill`
goal at the end of the clause, `orEndW()` answers `true` and the search does not end; with the
goal at the end of the side, `orSideW()` answers `true` and the search ends.

*One reading in the new sentence is Claude's, and is asked with it.* The user's sentence speaks
of a variable whose scope is inside a `|`. For a variable that two sides write, and nothing
outside the `|` writes, the new sentence gives each of the two sides the goal at its own end:
`(p(?m) | q(?m) | true)` becomes `(p(?m) & F | q(?m) & F | true)`, with `F` for the `fill` goal of
`?m`. The other reading, the goal once at the end of the body, would give the third side the
values that item 6 was about. A variable that is also written outside the `|` has the body as its
scope, as before: `(p(?m) | true), r(?m)` gets the goal at the end of the body.

*What changes with it:* §10 loses the item on `|` (point 26), and §9 gets one bullet: "**A
variable that only one side of `|` writes: its `fill` goal at the end of the body, or at the end
of that side.** Decided: at the end of the side. The side that does not write the variable would
get values that it says nothing of."

**The question.** Shall item 2 of the rule get this sentence, and §1 this paragraph?

**28. The user's idea for "one value is enough": a `fill` goal only for a variable that is used
(2026-12-23).** Answered: "ok.", to a question with two ways, the recommended one first. Read as
the recommended way: it stays open in proposal 060, and §10 says the form of point 3 as the
direction. Applied to the draft the same day as item 6 of §10.

The user, to the example of point 26, item 7: "As I rember,  rule translation - is narrow and
then fill.", and: "I think -- maybe apply adding of fill only for the variabes, which actually
used?"

*1. "narrow and then fill".* That is one of the two cases of the rule.

| where | the goals that the translation adds |
|---|---|
| a typed variable of the rule head gets a value from an untyped column: `rule ownOpen(?l: List[Bool]) :- srcOpen(?l)` | `narrow` after that goal, and `fillEach` at the end of the body (item 1, and the end of item 2) |
| a typed variable that the body writes and the rule head does not: `rule hasRed() :- colour(?c), isRed(?c)` | `SortDomain[Colour].fill(?c)` at the end of the body (item 2). No `narrow`: no untyped column is there |

`hasList` is the second row.

*2. The idea, as said: no `fill` goal for a variable that is not used.* Take "used" as "written
in more than one place". The program (not run: the new rules are not built):

```anthill
namespace m
  import anthill.prelude.{List, Bool, Int64}

  sort Colour
    entity red
    entity green
    entity blue
  end

  operation code(c: Colour) -> Int64 = match c
    case red -> 1
    case green -> 2
    case blue -> 3

  rule anyList(?l: List[Bool]) :- true
  rule hasList() :- anyList(?m)

  rule codeIs(?c: Colour, ?n: Int64) :- ?n <=> code(?c)
  rule hasCode3() :- codeIs(?c, 3)
  rule hasCode4() :- codeIs(?c, 4)

  rule single(?c: Colour, ?l: List[Colour]) :- ?l <=> [?c]
  rule singles(?l: List[Colour]) :- single(?c, ?l)
end
```

What the load makes of the four rules that have a variable in the body only, by item 2 as
approved. It is not a program to write:

```anthill
  rule hasList()   :- anyList(?m), SortDomain[List[Bool]].fill(?m)
  rule hasCode3()  :- codeIs(?c, 3), SortDomain[Colour].fill(?c)
  rule hasCode4()  :- codeIs(?c, 4), SortDomain[Colour].fill(?c)
  rule singles(?l) :- single(?c, ?l), SortDomain[Colour].fill(?c)
```

In each of the four, the body writes the variable once. So the idea, as said, takes all four
`fill` goals away.

| query | with the `fill` goal (item 2 as approved) | with no `fill` goal for a variable that is written once |
|---|---|---|
| `hasList()` | `true`, once for each list, without end | `true`, once |
| `hasCode3()` | `true`, once: `red` and `green` do not pass the call that waits, `blue` passes | the call `code(?c)` never runs, because `?c` never gets a value. The search ends with a goal that still waits |
| `hasCode4()` | no answer: no colour has the code 4 | the same: a goal that still waits, where "no answer" is right |
| `singles(?l)` | `[red]`, `[green]`, `[blue]` | `[?c]`: a list whose element has no value. The query's own `fill` goal does not go into a value (decision 39) |

So two things stand against the idea as said.

- *The `fill` goal does more than give values to the reader.* In `codeIs`, the call `code(?c)`
  waits while `?c` has no value (draft §3, the paragraph on an operation). The `fill` goal of the
  caller is what makes it run. Without that goal the test never runs. Kernel-language §5.3 says of
  such a goal today: "delay, re-ask on binding, flounder loudly at the end".
- *"Written once" is not "not used".* In `singles`, `?c` is written once, and it is a part of the
  value of `?l`, which is a variable of the rule head. Every value of `?c` is another answer.

*3. The idea in a form that holds.* Two changes to it.

- "Used" is read from the goals: a variable of the body is *in an answer* if a goal of the body
  has it together with a variable of the rule head, or together with a variable of the body that
  is in an answer.
- For a variable that is not in an answer, the `fill` goal is not taken away. It gives values
  until one passes the goals that wait, and then it gives no more.

| query | which variables are in an answer | answers, in this form |
|---|---|---|
| `hasList()` | `?m` is not: the rule head has no variable | `true`, once: the first list |
| `hasCode3()` | `?c` is not | `true`, once |
| `hasCode4()` | `?c` is not | no answer |
| `singles(?l)` | `?c` is: the goal `single(?c, ?l)` has it together with `?l` | `[red]`, `[green]`, `[blue]` |

In a query every variable is in an answer, so a query's `fill` goals give every value, as now.

*4. What it costs.*

- One more rule in the proposal: which variables are in an answer.
- Where two such variables stand in one goal, "the first value" is the first pair of values that
  passes, and not the first value of each. So the rule is about the group of goals, and the
  translation needs a way to say "the first answer of these goals" that does not drop the answers
  of the other goals of the body. A cut drops them. This is not worked out.

*5. What it gives, and what it does not change.* It takes away answers that repeat, and no
answer that differs. It also lets a search end: in `hasList(), other()`, where `other()` has no
answer, the search goes back into `hasList()` for the next list without end; in the form of point
3 it does not. Today's build repeats in the same way (§2.43, point 4: "`hasList()` would go on
without end, as it does today"), so leaving the point open takes nothing away from a program
that runs today.

*6. Recommended: not in proposal 060 now.* The reason: it changes no answer, only how often an
answer is given, so it can be added later with no program changed; and its second cost is not
worked out. §10 lists it as not decided, and says the form of point 3 as the direction:

> 6. **A variable that no answer holds.** Over `rule anyList(?l: List[Bool]) :- true`, the body
>    of `rule hasList() :- anyList(?m)` is translated to `anyList(?m),
>    SortDomain[List[Bool]].fill(?m)`. One list is enough to say that `hasList()` holds, and the
>    `fill` goal gives every list, so `hasList()` answers `true` once for each, without end. Not
>    decided. The direction: where no goal has the variable together with a variable of the rule
>    head, its `fill` goal gives values until one passes the goals that wait, and then no more.
>    The goal is not left out: it is what makes a waiting test run (`060-rewrite.md` §2.48,
>    point 28).

**The question.** Shall §10 list it so, as not decided with this direction? Or shall the form of
point 3 be worked out now and written into the rule?

**29. The list of changes to proposal 077, after decisions 38 to 47 (2026-12-23).** Its four
pieces are answered and applied to the draft's list.

*What this point is for.* The draft ends with a list, "Changes to proposal 077 that go with this
text": six passages of 077, each as "077 now", "New" and "Why". The review of 077
(`077-review-after-060.md` §6) found five more, changes 7 to 11. Both lists were written before
decisions 39 to 47. This point goes through them, a few at a time. Nothing of it is applied to
proposal 077: the list is applied when the text of 060 is approved.

*Where each change stands.* Read against the decisions; no program was run.

| change | passage of 077 | after decisions 38 to 47 |
|---|---|---|
| 1 | §9, "The rule": a first bullet, "A type is its check" | stands |
| 2 | §9, the bullet on a written domain's `check` | stands |
| 3 | §9, the table row of the guard | stands. One reference changes: its rule is in item 1 of 060's rule now, and no longer in §1 |
| 4 | open question 8, after its decision | **one sentence is against item 2 of the rule.** Piece 1, below |
| 5 | §9, "What it gives" | stands |
| 6 | §1, the bullet on a sort that writes its own domain | stands. One word: "lists" becomes "gives" |
| 7 (review) | §4, the equation `rule p(?x: T) :- body ≡ rule p(?x) :- body, SortDomain[T = T].fill(?x)` | to write anew: the equation gives a clause a `fill` goal for its own column, and decision 40 took that away. Piece 2 |
| 8 (review) | §7, "What stays": "the type guard in front of the body … and the fill after it" | to write anew: the `fill` goal stands at the end of the body or the query that writes the variable. Piece 2 |
| 9 (review) | §8, the row of stage S3b | stands |
| 10 (review) | open question 9, its reason | its final text was never written. Piece 3 |
| 11 (review) | open question 8, the amendment on a cut | replaced by decision 45. The draft's change 4 has the new sentence since point 20 |
| new | §1, "a bound value selects its one clause", and open question 10, "`fill` already checks a bound value" | decision 39: a `fill` goal does nothing for a variable that has a value. Piece 3 |
| new | §9, the member `check` | decisions 41 to 43: the test that `narrow` runs gives out the parts with no value, and `fillEach` gives them their values. Piece 3 |

*Piece 1: change 4, one sentence.* Change 4 adds a note after the decision of open question 8.

*Draft now* (the draft's change 4, "New", two sentences of it, word for word):

> A call that passes a new variable runs no `check`. It runs the `fill` after the
> body, if the variable has no value then.

*New:*

> A call that passes a new variable runs no `check` and no `fill` in the rule that it calls. The
> translation adds the `fill` goal at the end of the body, or the query, that writes the variable
> (060, "The rule", item 2; user, 2026-12-22). A `fill` goal does nothing for a variable that has
> a value, and it does not go into a value.

*Why:* decisions 39 and 40. "It runs the `fill` after the body" is the fill of the rule that is
called, which item 2 of the rule takes away.

With piece 1, the two small things of changes 3 and 6 in the table: the reference, and the word.

**The question.** Shall the draft's change 4 read so?

*Answered (2026-12-23):* "ok". Applied to the draft the same day, with the reference of change 3
and the word of change 6.

*Piece 2: changes 7 and 8, the two passages of 077 that give a rule a fill for its own column.*
Asked, and not answered yet. They are the review's changes, and they join the draft's list as
changes 7 and 8.

*Change 7. 077 §4, "A typed column is a requirement": the equation.*

*077 now* (word for word):

> ```anthill
> rule p(?x: T) :- body      ≡      rule p(?x) :- body, SortDomain[T = T].fill(?x)
> ```
>
> 060 §2.3 already writes this equation; it now holds literally. The generated goal is the member
> call, and its dictionary comes from the ordinary requirement machinery:

*New:* the equation and its first sentence go. In their place:

> **SUPERSEDED (060, "The rule"; user, 2026-12-22): a typed column gives its own clause no `fill`
> goal.** When a program is loaded, the translation adds the goal `SortDomain[T = B].fill(?b)` at
> the end of the body, or the query, that writes a typed variable `?b` which the rule head does
> not write. Where a typed variable of the rule head gets a value that nothing proves, it adds
> the goals `narrow` and `fillEach` (060 §3). Each added goal reads a `SortDomain`, and its
> dictionary comes from the ordinary requirement machinery:

The three bullets that follow in 077 (a concrete `T`; a `T` that mentions a type parameter; a `T`
not pinned at load) stay as they are, and so does the closing paragraph, "A typed column needs no
written `requires`".

*Why:* decision 40. The right-hand side of the equation is a clause with a `fill` goal for the
variable of its own rule head. Decision 29 had already taken the same line out of the draft of
060.

*Change 8. 077 §7, "What stays".*

*077 now* (word for word):

> The derived cases and their order (YR3N7, WI-743's two rules), generation by size (09E6M), the
> type guard in front of the body (its form: open question 8) and the fill after it, and every
> answer every row gives today — except, if 060.1 §9 is approved, the rows it moves on purpose
> (its *What it costs*: a citation that leaves a type for a value to decide is refused at load).

*New:* the same paragraph, and after it:

> *SUPERSEDED IN PART (060's rewrite; user, 2026-12-20 and 2026-12-22): the type guard in front
> of the body goes, and so does the fill after it. The caller proves each value that it passes,
> and a `fill` goal stands at the end of the body or the query that writes the variable (060,
> "The rule"). The derived cases, their order and generation by size stay. Which answers change
> is not counted yet (060 §10, item 3).*

*Why:* decisions 7 and 40. "Every answer every row gives today" cannot be said of the rewrite
before the count of stage S1 of ticket WI-20261221-KRBX3.

**The question.** Shall changes 7 and 8 read so, and join the draft's list?

*Answered (2026-12-23):* "yes". Applied to the draft the same day: changes 7 and 8 are in its
list.

*A correction of what I told the user.* With piece 2 I said that one piece is left. It is two.
Piece 3 is what proposal 077 says of `fill` and of `narrow`. Piece 4 is the review's two changes
that are left: one line of 077 §8, and the reason of open question 9. The numbers 9 to 11 are the
review's (`077-review-after-060.md` §6), and its change 11, the amendment on a cut, is in change 4
since point 20. So the two new changes of piece 3 are 12 and 13.

*Piece 3: changes 12 and 13. What a `fill` goal does for a variable that has a value, and what
`narrow` adds to `check`.* Asked, and not answered yet. Nothing was run: both are read from the
approved text of the draft.

*Change 12. 077 §1, the bullet on the cases of `fill`.*

*077 now* (word for word):

> - **The cases stay one clause per constructor, the constructor in the head** (YR3N7): a bound
>   value selects its one clause, an unbound one matches every head in clause order.

So in 077 a `fill` goal goes into a value that is there. For the list `[1, 2]` it takes the clause
of `cons`, and that clause asks `fill` of the rest of the list and of the first element. This is
the walk that decision 39 takes away.

*New:* the same bullet, and after it:

> *SUPERSEDED IN PART (060's rewrite; user, 2026-12-22): a `fill` goal runs these clauses only
> for a variable that has no value. For a variable that has a value the goal does nothing, and it
> does not go into the value. So `fill` tests no value that a variable has: `check` is the one
> test (§9). Some types have a `fill` that gives no value: an infinite primitive such as `Int64`,
> a function type, a spec, an abstract sort. Such a `fill` leaves the variable with no value, and
> it leaves no test waiting. A value that the variable gets later is proven, or is tested before
> the variable gets it (060 §1). This note holds where §9 and open questions 9 and 10 say that
> `fill` checks a bound value, that it is the outer-type test, or that it waits.*

*Why:* decision 39 (the user: "And for alread filled logical variable -  fill should be noop").
The draft has it in item 2 of the rule and in the table of its §1.

*The other passages of 077 that the note covers.* They stay as they are, and the note names them.

| passage of 077 (word for word) | what it says | under the note |
|---|---|---|
| §9, the uses of `domain` today: "an infinite primitive's `fill` (`Int64`, `BigInt`, `Float`, `String`: the waiting check)" | the `fill` of `Int64` is a test that waits for a value | the `fill` gives no value, and leaves no test |
| §9, the table: "whose `check` is the outer-type test and whose `fill` waits" | the same, for a type with no constructors | the same |
| open question 9: "`check` and `fill` are both the outer-type test, which waits on an unbound value and generates nothing" | the same | the same for `fill`. The note says nothing of `check` |
| open question 10: "`fill` already checks a bound value; the new member is the one that never generates" | a reason for the name `check` | `fill` tests no value that a variable has. The name stays |
| §9, measured 2026-11-27, item 1: "its FILL, which walks a bound value constructor by constructor" | what the build did on that day | a record of that day: no change |

*Two readings in the note are mine.*

- The draft says of `Int64`: "has a `fill` that gives none. It leaves the variable with no value"
  (§1). The note says the same of every type whose `fill` gives no value.
- "It leaves no test waiting" is read from decision 39: a `fill` that waited for a value would do
  nothing when the value comes.

*Left to the build ticket (WI-20261221-KRBX3), and not in the note:* how a block's clauses say
"nothing for a variable that has a value". 077 §9 wrote the waiting of `check` as an ordinary
clause, `rule check(?x) :- nonvar(?x), checkCase(?x)`, and not as a rule of the dispatch ("which
would have given `check` a semantics no rule in a sort has"). For `fill` the same would be a first
clause that asks whether the variable has a value. I found no goal in kernel-language or in
`stdlib/anthill/kernel/kernel.anthill` that asks this without waiting: `nonvar` waits. The other
way is a rule of the goal itself: a goal at `fill` whose argument has a value runs no clause. The
note says what the goal does, and not which of the two ways says it.

*Change 13. 077 §9, "The rule": a new bullet, after the bullet "`check` WAITS where `fill`
GENERATES".*

*077 now:* no such sentence.

*New:*

> - **`narrow` runs this `check`** (060 §3; user, 2026-12-22). A value that nothing proves is
>   tested by the goal `narrow[T](?v, ?x, ?open)`, which runs the `check` of `T` on the value of
>   `?v`. `?x` gets the value only if the check holds. Where the check waits on a part that has
>   no value, `narrow` also puts that part into the list `?open`, with the `SortDomain` whose
>   `check` waits on it. `fillEach(?open)` runs the `fill` of that `SortDomain` on each such
>   part. `narrow` has no clause written in Anthill: it is given for every type, as `check` and
>   `fill` are.

*Why:* decisions 41 to 43. The draft's §3 says that `narrow` is given "as `check` and `fill` are
(proposal 077)". So 077 says what `narrow` adds to `check`: the list of the parts on which the
check waits.

*What the bullet takes from the draft, and what it adds.* The draft's §3: "`?open` gets the list
of the parts of the value that have no value, each with the `SortDomain` of its type." The bullet
says which parts and which `SortDomain` in 077's words: the parts on which the check waits, each
with the `SortDomain` whose `check` waits on it. It is §2.45, point 11: the check "leaves a
waiting test for it, and goes on", and in way 1 it also "writes the part down in a list, with the
part's type". An example, over `rule srcOpen(?r) :- ?r <=> [true, ?]` and `rule ownOpen(?l:
List[Bool]) :- srcOpen(?l)`, whose body is translated to `srcOpen(?v), narrow[List[Bool]](?v, ?l,
?open), fillEach(?open)`:

| goal that runs | after it |
|---|---|
| `srcOpen(?v)` | `?v` is `[true, ?]` |
| `narrow[List[Bool]](?v, ?l, ?open)`: the `check` of `List[Bool]` tests `true`, and waits on the second element | `?l` is `[true, ?]`. `?open` has one entry: the second element, with `Bool`'s `SortDomain` |
| `fillEach(?open)`: it runs `Bool`'s `fill` on the second element, which has no value | `?l` is `[true, true]`. The next value comes when one more answer is read |

**The question.** Shall changes 12 and 13 read so, and join the draft's list?

*Answered (2026-12-23):* "ok". Applied to the draft the same day: changes 12 and 13 are in its
list.

*Piece 4: the review's changes 9 and 10. One line of 077 §8, and the reason of open question 9.*
Asked, and not answered yet. Nothing was run. It is the last piece of the list.

*Change 9. 077 §8, the row of stage S3b: the third of its three results.*

*077 now* (word for word):

> row 1's junk list refused by a `check`-only column

"Row 1" is the goal `firstX(5, cons(head: 5, tail: "junk"))` of 077 §9. A "`check`-only column" is
a column with no written type, for which the load found a type, and added a check and no fill.
That was built as step 5 of stage S3b (`docs/design/077-s3b-check-member.md`, "S3b.5").

*New:* the same words, and after them:

> *(built in step 5; taken back, user, 2026-12-20: a column with no written type has no type,
> and gets no check. 060, "A column with no written type".)*

*Why:* decisions 6 and 8. It is the same case as change 5, at another passage of 077.

*Change 10. 077, open question 9: the reason of its decision.*

The question was whether a type with no constructors has a `SortDomain` provision: a function
type, a spec, an abstract sort. Decided 2026-11-27: each has one. That decision is not changed.
Its reason names a thing that the rewrite takes away.

*077 now* (word for word):

> Two decisions of the same day need a dictionary at every typed column: trusted always wraps
> one (060.1 §8.18 — "trusted with no dictionary is not representable"), and it is what names
> the type to a goal over a parametrized relation (060.1 §8.16).

"Trusted", in 077, is a call that passes a value which the load has proven at the column's type.
Such a call runs no check and no fill in the rule that it calls. A call that is not trusted runs
both (077, open question 8, its table).

*New:* the same sentence, and after it:

> *SUPERSEDED IN PART (060's rewrite; user, 2026-12-20 to 2026-12-22): the decision stands, and
> its first reason goes. No call is trusted or not trusted: the caller proves each value that it
> passes, and the rule that is called runs nothing for its columns (060 §3). What needs a
> provision at every type is this: the goals that the translation adds read a `SortDomain`. They
> are a `fill` goal, for a typed variable that no rule head writes, and `narrow`, for a value
> that nothing proves (060, "The rule"). With a provision at every type, such a goal has one
> whatever the type is, and nothing asks, while the program runs, whether a type has a domain
> (user, 2026-12-19).*

*Why:* decision 7. Every call runs nothing in the rule that it calls, so no call is marked as
trusted, and "trusted always wraps one" is no reason any more.

*What the note does not say.* The second reason, "it is what names the type to a goal over a
parametrized relation (060.1 §8.16)", is proposal 060.1's. The draft's §4 says that the citation
fixes the type of a rule with a type parameter, and that the clauses are chosen for each
citation, at load. Whether 060.1 §8.16 changes with that is not gone through here: proposal 060.1
has no review after the rewrite yet.

*Change 11 of the review* (open question 8, the amendment on a cut) is in change 4 since point
20. The draft's list gets one line for it, so that the numbers stay the review's.

*After this piece the list is whole:* changes 1 to 10, 12 and 13, and the line for 11.

**The question.** Shall changes 9 and 10 read so, and join the draft's list?

*Answered (2026-12-23):* "ok". Applied to the draft the same day: changes 9 and 10 are in its
list, with the line for change 11. The list is whole: twelve passages of proposal 077. Nothing is
applied to proposal 077 itself.

**30. §7 of the draft: which goal reads the `SortDomain` of a type parameter, with an example
(2026-12-23).** Answered "yes", and applied.

*What this point is for.* The user, 2026-12-22, of the chapter: "translation does not include
example with non-trivial threading and complex types." The chapter got its §6 for that
(`060-translation.md`), and the user confirmed its rule: "providers are instantiated at the call,
and required conditions should be resolved and instantiated at call place (or should be in
requires in a place of a call)", and "yes - threading understanding is right". The draft has one
sentence for it, the last of its §7, and no program. This point brings the rule and one example
of the chapter's §6 into the draft. Nothing new is decided in it, and nothing was run.

*Draft now* (§7, its last paragraph, word for word):

> A typed column at a type parameter is such a requirement too: each citation passes the
> `SortDomain` of the type it fixes (077 §4).

*New:* the same paragraph, and after it:

> **Which goal reads that `SortDomain`.** A goal that the translation adds names a type:
> `SortDomain[E].fill(?x)`, `narrow[List[E]](?v, ?l, ?open)`. Where that type has a type parameter
> of the rule, the load does not know the type: each citation fixes it. So the added goal reads
> the `SortDomain` that the citation passed. The `SortDomain` of a type that is built from other
> types is put together at the goal that names the type: `List`'s with the element's, `Pair`'s
> with those of its two fields. If a part is a type parameter of the clause that has the goal,
> the part is the `SortDomain` that this clause was passed.
>
> Written:
>
> ```anthill
> namespace m
>   import anthill.prelude.{List, Bool}
>
>   sort Colour
>     entity red
>     entity green
>     entity blue
>   end
>
>   sort Pair[A, B]
>     entity pair(a: A, b: B)
>   end
>
>   rule dup[E](?l: List[E]) :- ?l <=> [?x, ?x]
>   rule dupPairs[F](?l: List[Pair[F, Bool]]) :- dup[Pair[F, Bool]](?l)
>   rule colourDups(?l: List[Pair[Colour, Bool]]) :- dupPairs[Colour](?l)
> end
> ```
>
> Translated, by hand. This is what the load makes of the three rules. It is not a program to
> write. A bracket at a rule head says that the clause is passed the `SortDomain` of that type
> parameter. A bracket at a goal says which `SortDomain` the goal passes.
>
> ```anthill
>   rule dup[E](?l) :- ?l <=> [?x, ?x], SortDomain[E].fill(?x)
>   rule dupPairs[F](?l) :- dup[Pair[F, Bool]](?l)
>   rule colourDups(?l) :- dupPairs[Colour](?l)
> ```
>
> | goal that the translation adds | item | why |
> |---|---|---|
> | `SortDomain[E].fill(?x)` at the end of `dup` | 2 | `?x` is an `E`: `<=>` joins it with an element of `?l`, a `List[E]`. `dup` writes `?x` only in its body |
> | nothing in `dupPairs` and `colourDups` | 1, 2 | their `?l` is in the rule head |
>
> | goal in the translated text | `SortDomain` | where it comes from |
> |---|---|---|
> | `dupPairs[Colour](?l)`, in `colourDups` | it passes `Colour`'s | the load finds it |
> | `dup[Pair[F, Bool]](?l)`, in `dupPairs` | it passes `Pair[F, Bool]`'s | put together from `Pair`'s, the one that `dupPairs` was passed for `F`, and `Bool`'s |
> | `SortDomain[E].fill(?x)`, in `dup` | it reads `E`'s | the one that `dup` was passed for `E`: the goal in `dupPairs` passed it |
>
> The query `colourDups(?l)` answers six lists, one for each pair of a colour and a boolean. The
> first is `[pair(a: red, b: true), pair(a: red, b: true)]`. A `narrow` goal reads its
> `SortDomain` in the same way.

*Why:* each goal that the translation adds names a type (the rule, items 1 and 2). Where that
type has a type parameter, a reader asks who passes its `SortDomain`, and who reads it. The draft
said it in one sentence, and showed no program.

*What stays in the chapter alone.* The rule `take[E]` over an untyped rule, where a `narrow` goal
reads the `SortDomain` of `List[E]` and each entry of `?open` has the `SortDomain` of its own
part. And the tables that show the two queries goal by goal.

*Size.* The new text has about 330 words. The plan of files in the draft's header is gone through
after this point: the draft has about 7 150 words of proposal text now, and its header still
plans three files.

**The question.** Shall §7 of the draft get this text, after its last paragraph?

*Answered (2026-12-23):* "yes". Applied to the draft the same day.

**31. `docs/terms.md`: three entries that the approved text of the draft contradicts
(2026-12-23).** Answered "yes", and applied.

*What this point is for.* The draft's header says: "Bound, unbound, ground, column, goal, caller,
callee, fill, check, walk, provider and refines are defined in `docs/terms.md`." That file was
written on 2026-12-20, before decisions 37 to 43. Three of its entries say what today's build
does, and the approved text of the draft says another thing. Each entry is shown as it is now,
word for word, and as it would read. Each new entry keeps one sentence on today's build: the
rewrite is not built, and proposal 077 and kernel-language use these words for the build of
today. Nothing was run.

*Entry "Fill"* (section "Domains").

*Now:*

> - **Fill.** `SortDomain[T = X].fill(?x)`. It gives each unbound variable in `?x` the values of
>   `X`'s domain, one answer per value. On a ground value it tests the value.

*New:*

> - **Fill.** `SortDomain[T = X].fill(?x)`. If `?x` has no value, it gives `?x` the values of
>   `X`'s domain, one answer per value. If `?x` has a value, it does nothing, and it does not go
>   into the value (proposal 060's rewrite; not built). Today's build goes into a value: it gives
>   each unbound variable in the value the values of its type, and it tests a ground value.

*Why:* decision 39, and the draft's rule, item 2: "If `?b` has a value, the goal does nothing."

*Entry "Walk"* (section "Domains").

*Now:*

> - **Walk.** Going over every part of a value: every element of a list, every field of an entity.
>   A check and a fill walk the value.

*New:*

> - **Walk.** Going over every part of a value: every element of a list, every field of an entity.
>   A check walks the value. In today's build a fill walks it too. In proposal 060's rewrite a
>   fill does not (not built).

*Why:* decision 39.

*Entry "Proven argument"* (section "Calls").

*Now:*

> - **Proven argument.** An argument the caller proves, at load, to be of the callee's column
>   type. It is a literal, a construction of proven parts, an effect-free call's result at its
>   declared type, or a variable of one of the caller's own typed columns. A call runs none of a
>   typed column's tests on a proven argument (WI-20261124-YFD7F).

*New:*

> - **Proven.** A value is proven at a type if the typing of its clause gives it that type. The
>   typing is done at load (kernel-language §5.3). In proposal 060's rewrite a value that nothing
>   proves is not passed at a typed position: the load refuses the clause, and the program
>   narrows the value (not built). In today's build a call runs none of a typed column's tests on
>   a proven argument (WI-20261124-YFD7F).

*Why:* decision 37. The entry has a list of its own of what proves a value, and the draft's §3
has none: it points to the typing that kernel-language §5.3 says (the user: "I'm not sure, that we
want to duplicate type deduction here."). The draft's word is "proven", of a value, and not only
of an argument.

*Three entries that stay as they are.* "Guard", "Inferred type", and the example under "Waiting"
(`rule fromBody(?x: Colour) :- ?x <=> red`, "the guard waits") say what today's build does. The
rewrite takes the guard away, and gives a column with no written type no type. The text of the
draft does not use these words: it has "guard" and "inferred" only where it quotes proposal 077.
So they stay until the rewrite is built.

**The question.** Shall the three entries of `docs/terms.md` read so?

*Answered (2026-12-23):* "yes". Applied the same day: the three entries of `docs/terms.md`. The
draft's header names "proven" among the words that the file defines.

**32. The plan of files: the draft is too long for three (2026-12-23).** Answered: one file
(decision 48). Applied.

*What this point is for.* The repository's rule for a proposal (CLAUDE.md): "Keep one under
~2,000 words, about four pages, so a person can read it in one sitting; a larger change is split
into numbered parts (`060.1`)." The draft's header plans three files, each with its own lines of
§9 and §10. That plan was counted on 2026-12-21, at about 5 100 words. The text has grown with
decisions 38 to 47, and the plan had no place for §7 and §8 under the limit.

*The words of the draft, counted 2026-12-23* (a script over `docs/design/060-draft.md`; the
header and the list of changes to proposal 077 are not proposal text, and are left out):

| section | words |
|---|---|
| "The rule", with its example | 911 |
| §1 "A typed column" | 568 |
| §2 "A column with no written type" | 143 |
| §3 "The caller proves what it passes" | 1 786 |
| §4 "Clauses of one rule at different types" | 1 152 |
| §5 "Facts" | 163 |
| §6 "The rule head as a term" | 308 |
| §7 "A requirement at a rule's type parameter" | 516 |
| §8 "A value the program writes" | 361 |
| §9 "What was weighed", 22 points | 1 077 |
| §10 "Not decided", 10 points | 566 |
| all | 7 551 |

*The header's plan, counted again.* Each file has its sections, and the points of §9 and §10
that speak of them. A file's own header, about 80 words, comes on top.

| file | sections | words of the sections | its points of §9 and §10 | together |
|---|---|---|---|---|
| 060 | the rule, §1, §2 | 1 622 | 494 | 2 116 |
| 060.2 | §3 | 1 786 | 524 | 2 310 |
| 060.3 | §4, §5, §6 | 1 623 | 442 | 2 065 |
| a fourth | §7, §8 | 877 | 183 | 1 060 |

Three of the four are over the limit.

*Way 1: five files, with §9 and §10 in a file of their own.*

| file | what it holds | words, about |
|---|---|---|
| 060 | the rule and its example, §1 "A typed column", §2 "A column with no written type" | 1 620 |
| 060.2 | §3 "The caller proves what it passes" | 1 790 |
| 060.3 | §4 "Clauses of one rule at different types", §5 "Facts", §6 "The rule head as a term" | 1 620 |
| 060.4 | §7 "A requirement at a rule's type parameter", §8 "A value the program writes" | 880 |
| 060.5 | §9 "What was weighed", §10 "Not decided" | 1 640 |

No sentence of a section changes. The section numbers change, and the pointers from one section
to another: a point of "What was weighed" that ends "(§3)" ends "(060.2)". Each file gets a short
header: what it is a part of, and which words it uses.

*Way 2: four files, each with its own points of §9 and §10, as the header plans.* Then about 120
words are cut from the file of the rule, 310 from the file of §3, and 70 from the file of §4 to
§6, and a little more for each header. Each cut takes away a sentence or an example that is
approved.

*Way 3: §3 in two files, and each file with its own points.* Six files. §3 has no place to cut it
in two: its examples of a refused clause use `narrowAndFill`, which the paragraph on `narrow`
introduces. So its paragraphs would be put in another order.

| | way 1 | way 2 | way 3 |
|---|---|---|---|
| files | 5 | 4 | 6 |
| approved sentences that change | none | about 500 words are cut | the order of §3's paragraphs |
| where a reader finds what was weighed for a section | in 060.5, by its pointer | in the same file | in the same file |

Recommended: way 1. The reason: it changes no approved sentence. Its cost: a reader of one part
goes to 060.5 for what was weighed.

*What is not one of the files.*

- The list of changes to proposal 077. It is applied to
  `docs/proposals/077-rule-members-and-domain-provisions.md` itself.
- The chapter `docs/design/060-translation.md`. It stays a design document. The draft has its
  rule ("The rule", first line and items 1 and 2), its table of what each added goal does (§1)
  and two of its examples (under the rule, and in §7). The chapter alone has the tables that show
  a query goal by goal, and the example of `narrow` with a type parameter.
- The table "What became of the present 060", at the end of the draft. It is deleted when the
  text is applied.

*The names of the files* (mine, and free to change): `060-clause-level-requirements-and-typed-
heads.md` keeps its name, because other proposals point to it. The new parts:
`060.2-the-caller-proves-what-it-passes.md`, `060.3-clauses-at-different-types.md`,
`060.4-type-parameters-and-written-values.md`, `060.5-what-was-weighed.md`. `060.1-written-rule-
requirements.md` is there already, and is not part of this rewrite.

*When the files are written.* After the readings of the whole text (§2.36): reading 2, §3;
reading 3, §4 to §6; reading 4, §7 to §10; reading 5, the list of changes to proposal 077.
Reading 1, "The rule", §1 and §2, is approved (2026-12-21), and each change to it since is
approved piece by piece (points 13, 16, 17 and 27).

**The question.** Shall the text become the five files of way 1, with what was weighed and what
is not decided in a file of their own?

*The user (2026-12-23):* "why we split it on many files?"

*The answer.* For one reason: the repository's rule on the size of a proposal. CLAUDE.md,
"Repository rules": "Keep one under ~2,000 words, about four pages, so a person can read it in
one sitting; a larger change is split into numbered parts (`060.1`)." The text has 7 551 words.
Nothing in the language asks for the split: no section needs a file of its own, and the split
changes no sentence.

*What the proposals beside it have* (counted 2026-12-23, `wc -w`): the present 060 has 5 376
words, 060.1 has 12 710, and 077 has 8 308. Each is one file, and over the rule.

*So the choice is the user's, between the rule and one file.*

| | files | the rule of 2 000 words | what changes in the approved text |
|---|---|---|---|
| five files (way 1) | 5 | kept | the pointers from one section to another |
| one file | 1 | set aside for 060: about 7 550 words | nothing |

A third way keeps the rule with one file: a short proposal of about 2 000 words, the rule with
its example and a few sentences for each section, and this text beside it as its design document.
It needs a new short text, to be written and approved. The user's rule of 2026-11-29 is of that
kind: "we should have compact feature description". It is not recommended now: the text that is
approved piece by piece is the long one.

**The question, again.** Five files, as the rule says, or one file of about 7 550 words?

*Answered (2026-12-23): one file.* The user: "I think we can have one file.  In guidelines,  we
can update, that the size will be proportioanl for the functionality supplied.  The main issue
why limit exists, that some proposals contains many text, which does not understanding and citing
tickets or just words which are not needed.   Let say, that '2000'. is a 'soft limit'." That is
decision 48. Applied the same day:

- CLAUDE.md, "Repository rules". *Before:* "Keep one under ~2,000 words, about four pages, so a
  person can read it in one sitting; a larger change is split into numbered parts (`060.1`)."
  *Now:* "Its size is proportional to the functionality it supplies: ~2,000 words, about four
  pages, is a SOFT limit. The limit is there because a proposal grows by text that does not help
  a reader understand the change — citations of tickets, words that are not needed. Cut that
  text; do not split a file to meet the number. A larger change may still be written as numbered
  parts (`060.1`)." The wording is mine, from the user's sentences, and is shown to the user.
- The draft's header: one file, and the table of three files is taken out. Change 6 of its list
  points to "060" where it pointed to "060.2".

*What the user's reason asks of the text itself.* A search of the draft's proposal text, "The
rule" to §10, for a ticket number, a date, a pointer into this record, and a sentence on today's
build (2026-12-23, a script; lines of `docs/design/060-draft.md`):

| what | where | how many |
|---|---|---|
| a ticket number | §10, items 3 and 3a | 2 |
| a date | §10, item 3a ("Decided 2026-12-21") | 1 |
| a pointer into `060-rewrite.md` or `060-068-ticket-review.md` | §10, eight of its items | 9 |
| a sentence on today's build ("Today …", "Before, …", "as it does today", "built") | §1, §3, §4, §9, §10 | 8 lines |

"The rule" to §9 have no ticket number, no date and no pointer into the record. The cuts in §10
are the next piece, shown as old and new.

**33. §10 of the draft without its ticket numbers (2026-12-23).** Answered "ok", and applied.

*What this point is for.* The user, 2026-12-23, on why the limit of 2 000 words exists: "some
proposals contains many text, which does not understanding and citing tickets or just words which
are not needed". The search of point 32 found such text in two items of §10, and nowhere else in
the text of the draft. Nothing was run but that search.

*Item 3.*

*Draft now* (word for word):

> 3. **How many programs these rules refuse.** Not counted. The count needs the rules built
>    behind a switch: stage S1 of ticket `WI-20261221-KRBX3`.

*New:*

> 3. **How many programs these rules refuse.** Not counted. The count needs the rules built
>    behind a switch.

*Item 3a.*

*Draft now* (word for word):

> 3a. **A goal that no clause applies to.** `p(true, ?y)`, over §4's `p`: `true` is a `Bool`. It
>    has no answer. Decided 2026-12-21: this proposal adds no refusal at load for it; what such a
>    goal answers is the search's matter. Today it answers nothing ("no solutions").
>    Where all clauses of a rule have one type at the column, today such a goal is a load error if
>    its argument is a literal, and it loads and answers nothing if its argument is an entity of
>    another sort (ticket `WI-20261207-BGPXB`, which asks for the refusal;
>    `060-068-ticket-review.md` §3.4).

*New:*

> 3a. **A goal that no clause applies to.** `p(true, ?y)`, over §4's `p`: `true` is a `Bool`, and
>    no clause of `p` applies to it. The goal has no answer, and this proposal adds no refusal at
>    load for it. Whether the load refuses such a goal is not decided here.

*Why:* the ticket numbers, the date and the two sentences on what today's build answers do not
help a reader understand the rule. What goes is kept in this record: decision 32, and §2.29 to
§2.30 with the measured programs.

*What stays in §10: the pointers into this record.* Seven items end with one, such as
"(`060-rewrite.md` §2.20)". Each says where an open point is written out in full. The user's rule
of 2026-11-29 has a proposal carry a pointer to the design document while a question is open. So
they stay.

*What stays in the rest of the text: six sentences that say what was before.* §4 "Before, a test
in front of each clause's body made that choice", §9 "Before, a clause tested each value it was
given", §3 "The load does this typing as it does today (kernel-language §5.3)", §1 "(kernel-
language §5.3, "The parameter form"; built)", and "proposal 072, not built" in §8 and §10. Each
says why the rule is there, or points to the spec. They are approved, and are not touched here.

**The question.** Shall items 3 and 3a of §10 read so?

*Answered (2026-12-23):* "ok". Applied to the draft the same day.

**34. Two passages of §4 of the draft, found while its reading was prepared (2026-12-23).**
Answered: "ok". Applied.

*What this point is for.* Reading 3 is §4 to §6 of the draft. On 2026-12-23 I told the user
that §4 to §10 hold. For two passages of §4 that was said too soon. They are corrected here,
before the reading is asked. Nothing was run: both are read from the text and from
`docs/kernel-language.md`.

**(1) The sentence on a type parameter.**

*Draft now* (word for word; §4, after the three cases):

> In a rule with a type parameter, the citation fixes the type. So the choice is made for each
> citation.

*What is wrong.* A goal stands between two rules: the rule that it calls, and the rule whose
clause has the goal. The sentence does not say which of the two has the type parameter. It holds
for the first. For the second it says the opposite of kernel-language §5.3: "The parameter is
rigid in the rule's body, as a sort's parameter is in a member. If the body fixes it, the rule is
refused". No decision of the user's is behind the sentence. It came from my analysis of
2026-12-20 (§2.6: "At a type parameter, the citation fixes the type, so the choice is made per
citation").

*The program.*

```anthill
namespace m
  import anthill.prelude.{List, Int64, String}

  rule p(?x: Int64, ?y: String) :- ?y <=> "Int"         -- clause 1
  rule p(?x: String, ?y: String) :- ?y <=> "String"     -- clause 2

  rule isList[E](?l: List[E]) :- true
  rule ints() :- isList([1, 2])                         -- loads

  rule viaT[T](?x: T, ?y: String) :- p(?x, ?y)          -- refused at load
end
```

| the goal | the rule that has the type parameter | what the load knows at the goal | the case of §4 |
|---|---|---|---|
| `isList([1, 2])`, in `ints` | `isList`, the rule that the goal calls | the goal fixes `E` as `Int64`, so the column's type is `List[Int64]` | case 1: the clause applies |
| `p(?x, ?y)`, in `viaT` | `viaT`, the rule whose clause has the goal | `?x` is a `T`. Inside `viaT` the load does not know `T`: a citation, such as `viaT[Int64](5, ?y)`, fixes it later | case 3 for clause 1 of `p`, and for clause 2: `viaT` is refused |

*The other reading of the sentence, and why it is not taken.* "The choice is made for each
citation of `viaT`": the citation `viaT[Int64](5, ?y)` takes clause 1 of `p`, and
`viaT[String]("a", ?y)` takes clause 2. Then the load goes through the body of `viaT` once more
for each citation of `viaT`, and through each rule that `viaT` calls with its `T`. The typing of
`viaT` would depend on the rules that cite it. The user, 2026-12-21: "Now, typing of rule is
independend from each other." And the reading changes what kernel-language §5.3 says of a type
parameter, which this proposal does not change (decision 37).

*New, in place of the two sentences:*

> If the rule that a goal calls has a type parameter, the goal fixes it (kernel-language §5.3:
> "Each citation fixes the parameter"). The column's type is then compared as the goal fixed it:
> over `rule isList[E](?l: List[E]) :- true`, the goal `isList([1, 2])` fixes `E` as `Int64`, and
> the column's type is `List[Int64]`. A type parameter of the clause that has the goal is case 3
> (the third example).

*New, at the end of §4:*

> **Case 3, third example: the argument's type is a type parameter of its own clause.**
>
> ```anthill
> rule viaT[T](?x: T, ?y: String) :- p(?x, ?y)          -- refused at load
> ```
>
> `?x` is a `T`, and `T` is a type parameter of `viaT`. Inside `viaT` the load does not know `T`:
> each citation of `viaT` fixes it later (kernel-language §5.3). So it is not known at load
> whether clause 1 of `p` applies, and the same holds for clause 2. `viaT` is refused. The
> program says more as `pAny` does: a clause for each type, with `narrowAndFill` in front of the
> goal.

*What "as `pAny` does" stands for* (in this record only; read from the rules, not run):

```anthill
rule viaTC[T](?x: T, ?y: String) :- narrowAndFill[Int64](?x, ?n), p(?n, ?y)     -- loads
rule viaTC[T](?x: T, ?y: String) :- narrowAndFill[String](?x, ?s), p(?s, ?y)    -- loads
```

The first column of `narrowAndFill` has no type, so it takes `?x`. `?n` is an `Int64`, so clause 1
of `p` applies in the first clause, and `?s` is a `String`, so clause 2 applies in the second.
`viaTC[Int64](5, ?y)` answers `"Int"`.

**(2) The comparison in case 2.**

*Draft now* (word for word; §4, case 2):

> It is as with a head that does not match a goal: `fact colour(red)` gives no answer to the goal
> `colour(blue)`. The goal is not false by that: another clause may answer it.

*New:*

> It is as with a head that does not match a goal: over §2's facts, `fact palette(red)` gives no
> answer to the goal `palette(green)`. The goal is not false by that: another clause may answer
> it, as `fact palette(green)` does.

*Why:* in the draft `colour` is the rule `rule colour(?c: Colour) :- true` ("The rule", §3 and
§10). Over that rule the goal `colour(blue)` holds, so the sentence says of `colour` what is not
so. The comparison needs a fact, and §2 has two: `fact palette(red)` and `fact palette(green)`.

**The question.** Shall the two passages of §4 read so?

*Answered (2026-12-23):* "ok". Both are written into §4 of the draft the same day: the sentence on
a type parameter, the third example of case 3 at the end of §4, and the comparison in case 2.

**35. Five small changes in §7 to §10 of the draft, found while their reading was prepared
(2026-12-23).** Answered: "yes". Made.

*What this point is for.* Reading 4 is §7 to §10 of the draft. The four sections were read
sentence by sentence against the rule, §1 to §6 as approved, and decisions 1 to 49 (read, and
nothing run). Five small things do not fit. They are corrected here, before the reading is asked.

**(1) One name for two sorts: `Pair`.**

| where | the sort | since |
|---|---|---|
| §7, the example with a type parameter (point 30); the chapter `060-translation.md`, §5 | `sort Pair[A, B]`, with `entity pair(a: A, b: B)` | 2026-12-22 |
| §8, the written domain | `sort Pair`, with `entity pair(a: Colour, b: Colour)` and a `fill` that gives the pairs of two different colours | 2026-12-20; the user's `entity pair(a: Colour, b: Colour) requires a != b` |

*New:* the sort of §7 and of the chapter gets another name. §8 keeps `Pair`.

| now | new |
|---|---|
| `sort Pair[A, B]` | `sort Two[A, B]` |
| `entity pair(a: A, b: B)` | `entity two(a: A, b: B)` |
| `rule dupPairs[F](?l: List[Pair[F, Bool]]) :- dup[Pair[F, Bool]](?l)` | `rule dupTwos[F](?l: List[Two[F, Bool]]) :- dup[Two[F, Bool]](?l)` |
| `rule colourDups(?l: List[Pair[Colour, Bool]]) :- dupPairs[Colour](?l)` | `rule colourDups(?l: List[Two[Colour, Bool]]) :- dupTwos[Colour](?l)` |
| `[pair(a: red, b: true), pair(a: red, b: true)]` | `[two(a: red, b: true), two(a: red, b: true)]` |

No sentence changes what it says. The chapter's second query, `take[Pair[Colour, Bool]](?l)`,
becomes `take[Two[Colour, Bool]](?l)`.

**(2) §9, "Unchanged": "dictionary".**

*Draft now* (word for word): "A dictionary is never a head argument. A rule body chooses no
provider."

*New:* "A provider is never a head argument. A rule body chooses no provider."

*Why:* the two words name one thing, and the text says "provider" everywhere else (§7;
`docs/terms.md`).

**(3) §9: a bullet for decision 49.** §9 has a bullet for each thing that was weighed. Point 34
weighed one more.

*Draft now:* no bullet.

*New*, after the bullet "A goal that knows only a wider sort, and a clause at a sort that refines
it":

> - **An argument whose type is a type parameter of its own clause, at a column of another type:
>   the choice made for each citation of the clause, or refused.** Decided: refused (§4). The
>   typing of a clause then does not depend on the rules that cite it.

**(4) §10, item 1: a sentence on today's build.**

*Draft now* (word for word):

> 1. **A refined type over another sort.** `OddInt` is the odd `Int64`s, with no constructors of
>    its own. Today the load takes `OddInt` and `Int64` for unrelated types. A later proposal
>    (`060-rewrite.md` §2.20).

*New:*

> 1. **A refined type over another sort.** `OddInt` is the odd `Int64`s, with no constructors of
>    its own. This proposal has no rule that makes an `OddInt` an `Int64`: the two are unrelated
>    types. A later proposal (`060-rewrite.md` §2.20).

*Why:* the proposal says how the language should be, and not what the build does today. In
point 33 I listed the sentences on today's build that stay, and left this one out of the list.

**(5) §10, item 2: "custom domain".**

*Draft now* (word for word): "A custom domain should come to mean a constructor with a proof
(proposal 072, not built)."

*New:* "A written domain should come to mean a constructor with a proof (proposal 072, not
built)."

*Why:* the item's own title, §8 and §9 say "written domain". One name for one thing.

**The question.** Shall the five changes be made?

*Answered (2026-12-23):* "yes". Made the same day. The sort of §7's example is `Two[A, B]` in the
draft (9 places of `Pair`, 3 of `pair(`, 9 of `dupPairs`) and in the chapter (27, 13 and 12, and
the import); §8 keeps `Pair`. §9 says "provider" and has the bullet for decision 49. §10's items 1
and 2 read as shown.

**36. A note on the build ticket, WI-20261221-KRBX3.** Asked 2026-12-23. Answered: "ok, approve".
Written on the ticket the same day, word for word as below (`anthill-todo feedback`; `fsck` says
"layout ok").

*Why a note.* The ticket's description says: "The new text of proposal 060 is drafted in
docs/design/060-draft.md. … The text is NOT approved yet". Its last note (2026-12-21) names
decisions up to 38 and ends: "reading 1 of the draft is approved … Readings 2 to 5 are open". Both
are out of date since today.

*The note, as it would be written:*

> 2026-12-23. STAGE S0 IS DONE: THE TEXT IS APPROVED AND WRITTEN. All five readings are approved
> (docs/design/060-rewrite.md §2.36). The text is
> docs/proposals/060-clause-level-requirements-and-typed-heads.md, one file. The thirteen changes
> to proposal 077 that go with it are written into 077. docs/design/060-draft.md is kept as it was
> approved, and is no longer the text.
>
> DECIDED SINCE THE NOTE OF 2026-12-21 (060-rewrite.md §2.1). 39, a `fill` goal does nothing for a
> variable that has a value, and does not go into a value. 40, a clause gets no `fill` goal for a
> typed variable of its own rule head: the goal stands at the end of the body, or the query, that
> writes the variable. 41 to 43, `narrow[T](?v, ?x, ?open)` has a third column for the parts with
> no value, `fillEach(?open)` gives them values, and the library writes `narrowAndFill[A](?x, ?y)`
> over the two. 45, in front of each cut, a `fill` goal for each typed variable that a goal before
> the cut has. 46, a new variable at clauses that write different types is refused at load. 47, a
> side of `|` is a scope. 49, an argument whose type is a type parameter of its own clause, at a
> column of another type, is refused at load.
>
> So one sentence of the note of 2026-12-21 is corrected: "The fill lists". A `fill` goal gives
> values only to a variable that has none, at the end of the scope that writes the variable.
>
> LEFT TO THIS TICKET BY THE TEXT, which says what the goals do and not how the build does it:
> how the clauses of a provision say "nothing for a variable that has a value" for `fill`; how the
> build finds the parts with no value where a block writes its `check` by hand; how the translated
> text passes a value that a typed variable already has; whether a rule whose translated body
> reads no `SortDomain` still takes one; how a stored answer of a tabled goal holds a goal that
> waits.
>
> NOT DECIDED IN THE TEXT (060 §10). Item 3, how many programs the rules refuse, needs the rules
> built behind a switch. Items 4 and 6 to 10 are asked of the user when a stage reaches them.
>
> WHEN THE RULES ARE BUILT: docs/kernel-language.md §5.3 is rewritten for them, with the user. 167
> lines in 65 files cite a section of the old text of 060 by its number ("060 §2.3"), in code,
> tests, kernel-language.md, tickets and other proposals. The old text is kept in
> docs/design/060-before-the-rewrite.md. The references in code, tests and kernel-language.md are
> changed to the new text then.

*What it does not do.* It adds no ticket and no dependency, and changes no stage of the ticket.

**37. Decision 49 and 060.1's own example, `tag[T]` (2026-12-23).** Answered: "Agree with way A" (decision 50).

The full version is `docs/design/060.1-review-after-060.md`, section 2, written when the user
asked for the review of proposal 060.1 ("let review 060.1"). In short: by decision 49, `rule
tag[T](?x: Wrap[T]) :- holder(h: ?x)`, over facts of `holder` at `Wrap[Int64]` and at
`Wrap[Colour]`, is refused at load. It loads today (measured,
`docs/measurements/060.1-review/tag-over-facts-today.txt`), by the user's decision of 2026-11-27
(060.1 §8.16): the goal takes the facts kept under the type that the citation's `SortDomain`
names. At point 34 I showed two ways, the choice made at load for each citation and the refusal.
I did not show this third way, which is the built one. The question: way A, `tag` stays refused
as 060 §4 says, or way B, a goal at a type parameter of its own clause takes its type from the
`SortDomain` that the citation passed. I recommend way A, for the reason of section 2.3 there: with way
B a value of a sort that refines the column's sort gets different answers through a rule with a
type parameter and through a goal that writes the type.

Point 10 is still not answered.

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
