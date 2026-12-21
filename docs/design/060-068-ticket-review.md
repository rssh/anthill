# Review of the open tickets of proposals 060 and 068

Written 2026-12-21, at the user's request: "let look on 060 and 068 implementation tickets and
review them", and "maybe add new for new workitems or add new dependencies".

**Done 2026-12-21.** The user answered "yes" to the question of section 9. The new work item is
`WI-20261221-KRBX3`. The dependencies of section 7 and the notes of section 8 are in the tickets.
Sections 1 to 5 are the review as it was written, before any ticket was changed.

## Words used here

- **The rewrite**: the new text of proposal 060, in [`060-draft.md`](060-draft.md). Its decisions
  are numbered in [`060-rewrite.md`](060-rewrite.md) §2.1. "Decision 8" means entry 8 of that list.
- **The 060 build**: the work that would build the rewrite. No ticket for it exists today.
- **Typed position**, **proven**, **at load**: as in [`../terms.md`](../terms.md).
- A ticket is named by its date and code: `WI-20261017-JTA3E`.

Each ticket gets one of four verdicts:

| verdict | meaning |
|---|---|
| **as written** | still needed, and the rewrite does not change what it asks |
| **built** | what it asks holds on today's build; what is left is named |
| **changes** | still needed, and the rewrite changes what it asks |
| **waits** | cannot be decided before a point of the rewrite is decided |

What I ran is in `docs/measurements/060-rewrite/tickets/` (`run.sh`, `today.txt`), on the debug CLI
built 2026-12-20. Where a line below says "read", I read the ticket and ran nothing.

## 1. What there is

| tag | delivered | open | rejected |
|---|---|---|---|
| `proposal-060.1` | 1 | 4 | 0 |
| `proposal-068` | 30 | 13 | 1 |
| `proposal-060` | no ticket carries this tag | | |

- The present 060 was built long ago, under older tickets (WI-742, WI-1040). Its open tickets
  today are the four of 060.1, and the ticket of proposal 077 (`WI-20261127-V69PS`, claimed), whose
  work the four are tied to.
- Proposal 068's five "Tracked by" tickets are all delivered. The 13 open tickets are not stages of
  the proposal. Each is one fault or one missing piece found while it was built.
- Three of the 13 name a ticket they wait on, and that ticket is delivered now. So all 13 can be
  started today.
- The queue today: 252 open (210 of them wait on nothing), 30 pre-opened, 2 claimed.

## 2. The result in one table

| ticket | what it asks, in one line | verdict | section |
|---|---|---|---|
| `WI-20261127-DAPCN` | 060.1 §9: a rule's types are known at load, stages S1–S5 | **changes**: S1–S4 are built; three of its six points are changed by the rewrite | 3.1 |
| `WI-20261205-SQ17T` | five places where a rule is refused and the same operation loads | **changes** in two of the five; three as written | 3.2 |
| `WI-20261207-50795` | the order of two goals changes whether a clause loads | **waits** on a point of the draft (5.2) | 3.3 |
| `WI-20261207-BGPXB` | a value of another sort at a typed column loads, and answers nothing | **as written**; it is the draft's open point 3a | 3.4 |
| `WI-20261127-V69PS` (077) | 077 stages S1–S5 | **changes**: the rest of its step 6c is replaced by the rewrite | 3.5 |
| `WI-20261116-HBMRB` | a guard at a sort's own parameter is never read | **built** | 3.6 |
| `WI-20261015-16DPK` | a call from a rule body that never ends hangs the search | **as written** | 4 |
| `WI-20261015-8JYER` | a lambda in a constraint, or in a fact, cannot be called | **as written** | 4 |
| `WI-20261017-JTA3E` | a rule body does not check a call's arguments | **built**; one small fault is left | 4.1 |
| `WI-20261024-TC54R` | a call's type bracket is not read in a rule body | **as written**; the rewrite needs it more | 4.2 |
| `WI-20261102-F5T9W` | a call of a spec's own body asks for the spec's requirement again | **as written** | 4 |
| `WI-20261102-Q5X28` | a call reached through a requirement is never run | **as written** | 4 |
| `WI-20261105-0NFCC` | a call with an unbound argument stays undecided where it could be answered | **as written** | 4 |
| `WI-20261105-MP9C8` (critical) | `?b.peek()` on a variable with no type answers its own text | **as written**, and the 060 build must wait for it | 4.3 |
| `WI-20261129-37RSR` | a term is never run unless the program says so: `eval`, `call` | **as written**; one link to decision 23 | 4.4 |
| `WI-20261129-V7KRE` | nothing inside a quote is computed in an operation body | **as written** | 4 |
| `WI-20261130-VB19N` | a provider's value at a place typed by its spec is undecided in a rule body | **as written**; easier after the 060 build | 4.5 |
| `WI-20261203-HDZJ4` | the same value passed to an operation stops a debug build | **as written** | 4.5 |
| `WI-20261203-JFXS6` | the refusal of `Set.empty()` tells the author to write a thing that does not load | **as written** | 4 |

## 3. The tickets of the 060 family

### 3.1 `WI-20261127-DAPCN`: 060.1 §9, stages S1–S5

**Where it stands (read).** S1 is measured. S2 is built and pushed. S3 and S4 were built inside
the 077 ticket, as the steps S3.1 to S3.5e of
[`077-s3-domains-by-head-and-typed-facts.md`](077-s3-domains-by-head-and-typed-facts.md); each is
marked "built" there. Left: S5, which is the text of `kernel-language.md`, and two cases carried
from an older ticket (`countAt[Colour, ByHeat]()`, and the case of `WI-…-0RRQP`). I did not run the
two cases.

**What the rewrite does to its six points.**

| 060.1 §9 says | built in | the rewrite |
|---|---|---|
| 1. A rule's type parameter needs no guard | S2 | not touched |
| 2. A column with no written type gets the type found in the rule's body, and callers are held to it (§8.21) | S2 | **taken back** by decision 8: such a column has no type (section 5.1) |
| 3. The type variables of unfilled slots | S3.2 | not touched |
| 4. Each fact is stored at its type, "written or inferred alike" | S3.4 | **changed** by decision 18: a fact with no declared type is untyped. And by decision 13: the type is part of one stored term, `TypedHead(relation, types(…), args(…))` |
| 5. Nothing finds a type by looking at a value | S3.5 | kept, and made stricter: the caller proves what it passes (decisions 7, 17) |
| 6. Each goal passes the `SortDomain` of a typed column | S3.3 | kept (decision 3). **What goes** is the test in front of the body (decision 7) |

**So** its last stage, the text, would describe points 2 and 4 as they are built, and the rewrite
changes both. The text should be written once, after the 060 build.

### 3.2 `WI-20261205-SQ17T`: five places where a rule is refused and the operation loads

| the ticket's point | under the rewrite |
|---|---|
| 1. A requirement at a larger type, `Show[List[E]]`, is not read in a rule | **as written**. The draft's §7 writes a rule's requirement as `requires Show[List[E]]`, and it must hold at any type |
| 2. A goal `same(cons(?x, nil()), …)` needs `Eq[List[A]]`, built from the clause's `Eq[A]` | **as written** |
| 3. `rule c4() :- a4(other())`, over `rule a4(?x: Leaf) :- true`, loads and answers nothing | **the same thing as `WI-…-BGPXB`** (3.4). One of its three cases changes: `c6() :- f6(other())` over `fact f6(leaf())`. The ticket wants it refused. Under decision 18 `f6` has no declared type, so `f6(other())` loads and answers nothing, as any goal that matches no fact |
| 4. A provider at a spec that no parameter carries, `rule mine(?x: Pairing.B)` | **as written** |
| 5. `rule c2(?o) :- outs2(it(n: 1), ?o)`: the query `c2(?o)` is refused, "the type of `c2`'s column is left open" | **its case changes** (my reading, not run). Under the rewrite `c2` as written is refused for another reason: `?o` is its own untyped column, and it is passed at a typed column. Written `rule c2(?o: List[Int64]) :- outs2(it(n: 1), ?o)`, the load must know that `outs2`'s guard fixes its `?e` at `Int64`, to see that `outs2`'s clause applies. That is the ticket's point, in a new program |

### 3.3 `WI-20261207-50795`: the order of two goals

**What it says (read).** Over a spec `Sp` that `Car` provides:

```anthill
rule dflted(?s, ?x) :- Sp.dflt(?s, ?x)
fact carSrc(car(n: 1))

rule concreteFirst(?r) :- carSrc(?s), dflted(?s, ?r)     -- loads; answers 43
rule abstractFirst(?r) :- dflted(?s, ?r), carSrc(?s)     -- refused: "expected Car, got Sp"
```

The two rules differ only in the order of their goals. The ticket asks that both load.

**Under the rewrite (my reading).** The whole program changes. `dflted` passes its own untyped
column `?s` to an operation, so it must write `?s: Sp`. `carSrc` is a fact with no declared type,
so it proves nothing about `?s`. And the draft's rule of proof speaks of "an earlier goal": it
reads a body in order, on purpose. So the ticket's question is now a question for the draft:
**section 5.2**. The ticket waits for that answer.

### 3.4 `WI-20261207-BGPXB`: a value of another sort at a typed column

**Measured today** (`bgpxb.anthill`, `bgpxb2.anthill`):

```anthill
rule allBase(?x: Base) :- true
rule twin() :- allBase(narrow(k: 3))      -- loads; twin() answers nothing
rule lit() :- allBase(3)                  -- refused at load: "expected Base, got Int64"
```

`narrow` here is an entity of the ticket's sort `Narrow`. The ticket asks that `twin` be refused,
as `lit` is, and as an operation refuses the same argument.

**Under the rewrite.** This is the draft's open point 3a, "a goal that no clause applies to". The
draft says "not decided". Two tickets that the user agreed to file ask for the refusal: this one
(2026-12-07), and point 3 of `WI-…-SQ17T` (2026-12-05: "a rule is held to what an operation is
held to"). The ticket does not depend on the rewrite (my reading): where all clauses of a relation
have one type at the column, it can be built on today's tree.

### 3.5 `WI-20261127-V69PS`: proposal 077

**Where it stands.** Claimed. Step 6c.1 is built and not committed. The rest of step 6c is the
hidden check in front of a typed rule's body. The ticket's description still calls it binding:
"a call that is not trusted runs the deep check in front of its body and the fill after it".

**Under the rewrite** that check is not built: the caller proves what it passes (decision 7). The
ticket's stage S4 (the table of domains removed; the primitive types' domains written in the
standard library) does not depend on the rewrite (my reading). Its stage S5, the text, does, for
the same reason as in 3.1.

### 3.6 Others that name 060

| ticket | note |
|---|---|
| `WI-20261116-HBMRB` (waits on DAPCN) | **built.** Measured today (`hbmrb-holder.anthill`, `hbmrb.anthill`): with `requires Marker[T = T]` on the sort, `t1()` answers `true`; without it the rule is refused at load, and the message says what to write. Both are what the ticket asked for. Left: check that a test drives the two |
| `WI-20261102-2KC3A` | **as written.** scaland does not read `rule p(x: T)`. The draft's §1 uses that form |
| `WI-20261017-WPBXQ` (072) | carries the note of decision 25 already (2026-12-20) |
| `WI-20261208-JPR49` | carries the note of decision 5 already (2026-12-20) |
| `WI-20260911-WT8WG`, `WI-20260925-SHED7`, `WI-20260910-6ARRN` | read at the head only. `SHED7`'s solver needs the fill after the body to give values to an unbound variable; decisions 3 and 4 keep that |

## 4. The tickets of 068

Seven of the 13 do not meet the rewrite at all. One line each (read, not run):

| ticket | what it asks |
|---|---|
| `WI-20261015-16DPK` | A call from a rule body that never ends has no limit of steps, so the search hangs. To decide: which limit, and what the goal answers then |
| `WI-20261015-8JYER` | A lambda written in a constraint, or held by a fact, keeps a mark of the parser, and cannot be called. The same lambda in a rule body works |
| `WI-20261102-F5T9W` | A call of a spec's own default body is asked for the spec's `requires` again, at the spec's own parameters. Its ticket to wait on is delivered |
| `WI-20261102-Q5X28` | A call reached through a requirement reads the spec's effects as unknown, and is never run. To decide with the user |
| `WI-20261105-0NFCC` | A call with an unbound argument stays undecided, where the argument beside it is a list built in the rule. Never a wrong answer |
| `WI-20261129-V7KRE` | An operation body computes inside a written quote; a quote is not a `Term` outside a rule head |
| `WI-20261203-JFXS6` | The refusal of `Set.empty()` tells the author to write a bracket that does not load. Its ticket to wait on is delivered |

The other six meet the rewrite. Each has a section.

### 4.1 `WI-20261017-JTA3E`: a rule body does not check a call's arguments — built

Over `operation needs_int(n: Int64) -> Int64 = n`:

| the ticket's rule | when filed, 2026-10-17 | today (measured) |
|---|---|---|
| `rule passThrough(?x) :- ?x <=> needs_int("s")` | loads; answers `"s"` | refused: "type mismatch in needs_int.n (op-arg): expected Int64, got String" |
| `rule arith(?x) :- ?x <=> inc("s")` | loads | refused, the same message |
| `rule viaCall(?x) :- ?x <=> needs_int(str_op())` | loads | refused, with **two** messages |
| `rule viaGoal() :- needs_int_b("s")` | loads | refused |
| `rule dataSlot() :- holds(needs_int("s"))` | "decide: in or out" | refused: a call in a goal's argument is checked too |
| `operation viaOp() -> Int64 = needs_int(str_op())` | refused | refused, with one message |

**What is left.** `viaCall` has one fault and gets two messages. The second has its two types the
wrong way round: "type mismatch in str_op.return (op-return): expected String, got Int64". The
operation body gets one message for the same call. I did not trace which later ticket built the
check.

### 4.2 `WI-20261024-TC54R`: a call's type bracket in a rule body

**As written.** The ticket it waits on is delivered. **The rewrite needs it more** (my reading).
Today a call that leaves a type open inside a rule may load, because the rule's untyped column
takes the open type (060.1 §8.21). Decision 8 takes that away. Such a rule then writes its column's
type, or writes the type in the call's bracket, and the bracket is this ticket.

### 4.3 `WI-20261105-MP9C8` (critical): a dot on a variable with no type

**Measured today** (`mp9c8.anthill`), over `entity box(v: Int64)` with `operation peek(b: Self)`:

```anthill
rule u(?b, ?x) :- ?x <=> ?b.peek()            -- u(box(v: 4), ?x) answers  ?x = box(v: 4).peek
rule typed(?b: Box, ?x) :- ?x <=> ?b.peek()   -- typed(box(v: 4), ?x) answers  ?x = 4
```

The first answer is wrong, and it is given with no warning. The ticket asks for a refusal at load.

**Under the rewrite the fault reaches further** (my reading). Today a variable often gets a type
that the load finds in another rule's body. Decision 8 removes those types. So more variables have
no type, and a dot on each of them would give this wrong answer. **The 060 build must not start
before this refusal is built.**

### 4.4 `WI-20261129-37RSR`: a term is never run unless the program says so

**As written.** One link (my reading). The ticket adds `eval[T](t: Term) -> T`, which "checks at
run time that the value is a `T`". Under decision 23 a type is its check, `SortDomain[T].check(v)`.
So `eval`'s test is that check, and `eval` takes the `SortDomain` of `T` from its caller.

### 4.5 `WI-20261130-VB19N` and `WI-20261203-HDZJ4`: a provider's value at its spec

**As written.** In a rule body, `?s <=> {1, 2}, Set.contains(?s, 1)` is undecided today: the value
reaches `Set.contains` without its provider. `HDZJ4` is the same value passed to an operation: a
debug build stops with an internal error.

**After the 060 build** (my reading) the type of every value at a typed position is known at load,
or the clause is refused. So the case "the type is not known here", which `VB19N` must work around,
is gone. `VB19N` is smaller after the build. `HDZJ4` is small and can be done now.

## 5. What the review found for the draft

### 5.1 An older decision that the rewrite takes back is already built

060.1 §8.21 (the user, 2026-11-28): "An untyped column's inferred type is the rule's signature, as
a written one is". It is built (S2), and it is why this is refused today (measured earlier,
`narrow/l-body-read.anthill`):

```anthill
rule intList(?x) :- SortDomain[List[Int64]].check(?x)
rule bad() :- intList("a")     -- refused today: "expected List[T = Int64], got String"
```

Decision 8 says the opposite: `intList`'s column has no type, `bad` loads, and `bad()` answers
nothing. `060-rewrite.md` does not name §8.21. The 060 build takes this part of S2 out again.

### 5.2 The order of two goals: one sentence of the draft is wrong, and one point is open

`src` is a relation of two facts with no declared type: `fact src(5)` and `fact src("junk")`.
`rule isInt(?n: Int64) :- true`. Measured today (`late.anthill`, `late-rule.anthill`,
`late-then.anthill`, `late-fill-only.anthill`):

| rule | today (measured) | the draft, read word for word (my reading; nothing of the draft is built) |
|---|---|---|
| `early(?x) :- src(?y), ?x <=> Int64.add(?y, 1)` | refused at load | refused |
| `late(?x) :- ?x <=> Int64.add(?y, 1), src(?y)` | refused at load, the same message | **loads**: "A variable that no earlier goal binds needs no proof" |
| `earlyRule(?y) :- src(?y), isInt(?y)` | loads; `5` | refused |
| `lateRule(?y) :- isInt(?y), src(?y)` | loads; `5` | loads; `5` |
| `lateThen(?x) :- isInt(?y), src(?y), ?x <=> Int64.add(?y, 1)` | loads; `6` | loads; `6` |
| `lateFillOnly(?y) :- SortDomain[Int64].fill(?y), src(?y)` | loads; `5` | loads; `5` |

**Point 1: the draft's sentence is wrong for an operation's parameter.** `late` would hand `"junk"`
to `Int64.add`. An operation has no fill that could test the value later. Today's build refuses
both orders, with one message: "expected Int64, got a value of some type: `src._1` has no type its
clauses share; a test narrows `y` first". The draft should say: at an operation's parameter, the
variable must be proven by the goal that binds it, wherever that goal is written.

**Point 2, open: at a rule's typed column the order decides.** `earlyRule` and `lateRule` have the
same two goals. In `lateRule` the variable is unbound at `isInt`. The fill of `Int64` cannot list
its values, so it waits. `src` binds `?y`, and the waiting fill tests the value then: `5` stays,
`"junk"` goes. The last line of the table shows the same with the fill written out. So under the
draft one order is refused and the other loads and tests the value when the program runs. This is
what `WI-…-50795` calls a fault. It also bears on the open question of `narrow`
(`060-rewrite.md` §2.25): a typed goal written before the goal that binds is already a test of
the value, with one variable and nothing new.

**Point 3, measured after the review, the same day.** Two goals that wait for one variable run in
the order they are written. So today `rule lenCheckSrc(?x) :- ?x <=> len2(?l),
SortDomain[List[Int64]].check(?l), src3(?l)` loads, and its run calls `len2("junk")` before the
check: a warning, and a search marked incomplete. The program and the table are in
`060-rewrite.md` §2.26, point 5. Point 1 is corrected in the draft. The user's answer on a typed
rule called with a variable that an untyped goal has (refused at load) is point 6 there. The user
confirmed the rule on 2026-12-21 ("yes"; decision 28 there): both orders of the two goals are
refused. What that rule does not cover is measured in §2.27 there, and is open.

### 5.3 The draft's point 3a said too much

It said: "Where all clauses of a rule have one type at the column, today such a goal is a load
error." That holds for a literal and not for an entity of another sort (3.4). The sentence is
corrected in the draft.

### 5.4 The word "narrowing" has a meaning already

Proposal 068 and `WI-…-0NFCC` use "narrowing" for this: a call has an unbound argument, and the
search answers it by trying each case of the operation's `match`. The build's messages also use
"narrows" for a test of a type ("a test narrows `y` first"). A rule of the standard library named
`narrow` would be the second use. Only a note for the choice of the name.

## 6. The new work item: `WI-20261221-KRBX3` (filed 2026-12-21)

One ticket with stages, as `DAPCN` and `V69PS` are. Tag: `proposal-060`. Its description has the
rules to build, the stages below, what it waits on and its acceptance.

**Title.** Proposal 060 rewritten: the caller proves what it passes, and a rule's clauses are
chosen at load. Stages S0–S5, S1 first.

| stage | what | from decisions |
|---|---|---|
| **S0** | The text is approved. The open points are decided first: `narrow` and its sign, point 3a, section 5.2 here. Then proposals 060 and 060.2 are written from the draft, and the six changes to 077 are applied | 27 |
| **S1** | Measure, nothing built. Behind a switch, count in the gate, the standard library and the examples: clauses that pass their own untyped column at a typed position; goals that pass a value with no proof; goals where the choice of a clause is not known at load; goals that no clause applies to; callers held today to a type found in another rule's body. The plan is revised with the user on the counts | 6, 8, 17, 24 |
| **S2** | Every clause head is stored as one term, `TypedHead(relation, types(…), args(…))`. The choice among a rule's clauses by column type is made at load. The test when the program runs still stands, so no answer moves | 10, 13, 15, 24 |
| **S3** | The rule of proof at every typed position. A column with no written type has no type. A fact with no declared type is untyped. A value the program writes is checked at load. The standard library, the examples and the tests write their types | 6, 7, 8, 9, 17, 18, 20, 23, 25 |
| **S4** | The test in front of a typed rule's body is removed. A debug switch, off by default, tests each result of a host operation | 7, 21 |
| **S5** | The text of `kernel-language.md`, agreed first. With it: the last stage of `DAPCN` and the text of 077 | |

Not in it: the bridge from an untyped value to a typed rule (decision 19) and the refined type
over another sort. Both are later proposals.

## 7. Dependencies (done 2026-12-21)

| ticket | change | why |
|---|---|---|
| `WI-20261221-KRBX3` | waits on `WI-20261127-V69PS` | it builds on `SortDomain.check` and on the typed facts of that ticket, and it replaces that ticket's hidden check |
| `WI-20261221-KRBX3` | waits on `WI-20261105-MP9C8` | section 4.3: more variables lose their type, and a dot on such a variable answers wrong today |
| `WI-20261127-DAPCN` | waits on `WI-20261221-KRBX3` | section 3.1: its last stage is text that the rewrite changes |
| `WI-20261207-50795` | waits on `WI-20261221-KRBX3` | section 3.3: its program changes, and its question is decided in S0 |
| `WI-20261116-HBMRB` | no longer waits on `DAPCN` | section 3.6: what it waited for is built |

No edge, only an order I recommend: `WI-…-BGPXB` and `WI-…-TC54R` before S3; `WI-…-HDZJ4` now;
`WI-…-VB19N` after S3.

## 8. Notes on existing tickets (written 2026-12-21)

Each is a note added to the ticket ("feedback"), with the measurement and a link to this file.

| ticket | note |
|---|---|
| `WI-20261017-JTA3E` | its cases are refused today (4.1). Left: one fault reported twice, the second message with its types the wrong way round. Small: fix it with the ticket's tests, then deliver |
| `WI-20261116-HBMRB` | built (3.6). Left: check that a test drives `t1` and `tf`, then deliver |
| `WI-20261105-MP9C8` | under the rewrite the refusal is for every variable with no type, not a head variable alone; the 060 build waits on it |
| `WI-20261205-SQ17T` | point 3 is `BGPXB`'s; its case `c6` changes under decision 18; the case of point 5 is rewritten (3.2) |
| `WI-20261207-BGPXB` | it is the draft's point 3a; it can be built on today's tree where all clauses have one type |
| `WI-20261207-50795` | section 3.3 and 5.2 |
| `WI-20261127-DAPCN` | section 3.1: what is built, what the rewrite changes, what is left |
| `WI-20261127-V69PS` | the rest of step 6c is replaced by the rewrite; S4 does not depend on it |
| `WI-20261129-37RSR` | `eval`'s test is `SortDomain[T].check` (4.4) |
| `WI-20261024-TC54R` | the rewrite needs it more (4.2) |

One more, not a ticket: proposal 068's status line says "Draft (2026-09-26)", and its five tracked
tickets are delivered. I propose "Implemented", with the date of the last one, 2026-11-05. This is
a change to a proposal's text, so it was not part of the question in section 9, and it is **not
done**. Say so if you want it.

**The queue after this** (read from the ticket tool, 2026-12-21): 253 open, one more than before.
210 of them wait on nothing, as before: the new ticket waits on two, `50795` waits now, and `HBMRB`
waits on nothing now. Two tickets need only small work before they are delivered: `JTA3E` and
`HBMRB`.

## 9. The question, and its answer

**Answered by the user 2026-12-21: "yes".** All three were done the same day.

The question was: **Shall I file the new work item of section 6, add the five dependencies of
section 7, and write the ten notes of section 8?**

- **Yes, as listed.** All three.
- **Only the notes and `HBMRB`'s dependency.** The new ticket, and the three edges that point to
  it, wait until the draft's text is approved.
- **Not yet.** Nothing is changed.

I recommend the first. The new ticket's stage S0 names the points that are still open, so it does
not claim that the text is decided.
