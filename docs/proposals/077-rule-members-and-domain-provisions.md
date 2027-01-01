# 077: A spec's rule member is implemented by a provision — a sort's domain is an ordinary `SortDomain` provision

## Status: Draft (2026-11-27), WAITING ON [076](076-goal-scope-in-the-search.md). Written with the user while working WI-20260911-WT8WG: the user's call, "fix the general machinery", over making the per-sort table the one source. Nothing is built. ORDER, decided with the user the same day: 076 first. Programs that lean on domains are not written today because the first attempts were too slow — a typed column generating where it should check (WI-20261115-YR3N7), then checking its whole value again at every call (WI-20261124-YFD7F: 20 s and 7.6 GB at n = 400), then the search itself (076: `2^k` after `k` ground goals, the copied resolvent) — so the machine comes before the reorganisation. 077 is designed after 076's Stage A, together with YFD7F's dictionary channel and the fairness question, now 076's Stage D (moved there from open question 2 the same day). §5's three changes to the requirement machinery are the open part and are measured before anything else (§8, S1). §9 (the type test `anthill.kernel.domain` moved into `SortDomain` as the member `check`, threaded as `fill` is) added with the user the same day; §2 corrected the same day (a provision is an anonymous sort, its rules that sort's — not the providing sort's), with §1's unconditional case and open question 7. ORDER ACROSS 060.1 §9, 076 AND 077 (from a review of the three together, 2026-11-27, written here at the user's word; each stage's own acceptance unchanged): (1) 076 Stage A; (2) 060.1 §9 S1–S2; (3) 077 S1–S2; (4) 060.1 §9 S3–S4 together with 077 S3, so §5.2 is never built; (5) 077 S3b with YFD7F's trusted slot; (6) 076 Stages B and C; (7) 076 Stage D, after A, B and C (076 open question 10, decided 2026-11-28), its declaration on `SortDomain.fill` needing (3); (8) 077 S4–S5. The marks "if 060.1 §9 is approved" in §4, §5.2, §6, §7, §8 and §9 were completed in the same review.

## Tracked by: WI-20261127-V69PS, tagged `proposal-077` (stages S1–S5, S1 first); it depends on WI-20261127-AGR9S (076 Stage A) and WI-20261127-DAPCN (060.1 §9). WI-20260911-WT8WG depends on it.

## Amends: [052](052-rules-as-stream-valued-operations.md) (a `Relation` applied in goal position runs its rule in place — open question 6), [060](060-clause-level-requirements-and-typed-heads.md) §2.3 of its text before the rewrite of 2026-12-23 ([060-before-the-rewrite.md](../design/060-before-the-rewrite.md); how `fill` is threaded. "060 §2.3" below is that text), [066](066-provision-member-blocks.md) §3 (a `where` block holds operations only), [067](067-fillable.md) §3 (`fill` found "through a map of the rule member's own"); `docs/kernel-language.md` §5.3 (*A closed sort defines its domain*; WI-742's `domain(?x, T)`, and C666A's admission through that guard — §9) and §8.7.

## Relates to: WI-20260911-WT8WG (retires `<Sort>.domain`; its items 3 and 4 are this proposal), [060.1](060.1-written-rule-requirements.md) (a rule declares its requirements), [077.1](077.1-fill-for-every-type-check-where-a-value-can-be-tested.md) (`fill` moves to `SortDomainFill`; a type may provide no `SortDomain`), [065](065-type-value-requirement.md) (`TypeValue`, derived for every sort, never written), WI-20260830-X9PB4 (the wildcard rule), WI-860 (a passed dictionary and a local row must agree), WI-20261115-YR3N7 (the head decides the mode), WI-20260911-09E6M (generation by size), WI-20261116-HWD8A (tuple domains), WI-20260911-5TK6B (`Bool`), WI-20261124-YFD7F (the trusted slot, and S4's check-only column — §9).

## The problem

A sort's domain is read through two mechanisms, and they answer differently.

**The per-sort table** (`KnowledgeBase::sort_domains`, one `SortDomainEntry` per sort, written by
`kb::fill_derive`) is what almost everything reads: the resolver's `apply_domain` (which relation
fills a sort), a typed column at a concrete type (its dictionary built from the TYPE at run time,
`domain_evidence_of_type`), a citation's route (`typing::sort_domain_route`), and every sub-domain
inside a fill (`__domain_sub(?self, k)`).

**The `SortDomain` provision rows** (`List provides SortDomain[T = List[T = T]] :- SortDomain[T = T]`)
are read only where a program writes `requires SortDomain[T = X]` on an operation or a sort: the
general requirement machinery resolves the call site's requirement against them. They are derived
FROM the table (`kb::sort_domain_derive`), and only on demand.

MEASURED 2026-11-27 on the delivered tree, each row a probe run and then deleted:

1. **The two disagree where a provision is written.** With `sort W { entity w  provides
   SortDomain[T = Colour]  rule domain(?x) :- ?x <=> red() }`: through a `requires SortDomain[T = X]`
   slot at `X = Colour`, 1 answer (`red`, pinned by `wi_je2mt_provision_at_its_carrier_test`); through
   a typed column `rule typed(?x: Colour) :- true`, 3; through `W`'s own `rule typedW(?x: W) :- true`,
   none — `W`'s entry runs its written relation, which answers a `Colour`.
2. **The general path refuses its own form.** `rule declaredSD[A](?w: List[T = A]) :- SortDomain[T =
   A], ?w <=> [?]` cited as `declaredSD[A = Colour](?w)` from a rule body (060.1's spelling) does not
   load: (a) "no impl provides `anthill.reflect.SortDomain`; declare `provides …` on the carrier",
   because the demand gate (`typing::any_requirement_names_one_of`) counts a sort's and an
   operation's `requires` and not a rule's guard — an unrelated `operation opener[X]() requires
   SortDomain[T = X]` in the file removes this error; (b) then "expected a requirement of
   `SortDomain` the clause declares … A call at a concrete type needs no requirement", a message
   contradicting the call it refuses.
3. **The table copies the requirement layout by hand.** `SortDomainEntry::sub_offset` is the general
   machinery's layout (`SortDomain`'s own chain, the sort's sort-level `requires`, then the
   conditions — `typing::sort_domain_sub_offset`), recorded so a derived clause's `__domain_sub(?self,
   k)` reads the right slot, and checked against the rows only after they exist.
4. **A hand-written domain cannot read its element's domain.** A written domain's reads are handed
   the whole dictionary or `__unrouted` (`resolve::fill_goal`'s `Written` arm), so a parameterised
   written domain is refused at load. Driven with the type passed explicitly, the shape is sound:
   `rule boxCase(?t, box(v: ?v)) :- ?t <=> Box[T = ?e], apply_domain(?e, ?v)` answers 4 at `X =
   Colour`, 2 at `X = One`, 3 at `X = Box[T = One]`, through a rigid `X`.
5. **The table is a one-member `SortOpsTable`.** An operation member is found by `impl` through
   `SortOpsTable.by_impl` (impl sort → operation SHORT name → target). `fill` was first filed there
   and collided with any operation of the provider named `fill` (067 §3), so the rule member got a
   map of its own.

**WHY THE TABLE WAS BUILT** — the recorded reasons, all three from one fact, that a type has exactly
one domain and nothing is chosen:

- **Cost.** Deriving `SortDomain` and `Fillable` rows for every sort cost ~115 ms per load in a debug
  build (`ANTHILL_LOAD_TIMING=1`, 2026-09-25), the typer re-checking a bigger provision relation —
  so rows are derived on demand, and without rows the general machinery answers no typed column.
- **No search.** A column whose type is not pinned at load (`?x: List` is `List[T = ?t]`) would ask
  `SortDomain[T = ?]`, and the wildcard rule (X9PB4, `sort_goal_with_wildcards`) matches every
  provider and comes back ambiguous. The table needs no search: the type's head names the provider.
- **Open conditions.** 060 §2.3 decided that a condition is resolved when `fill` reads it, and a
  read waits while its type is unpinned (`[]`'s `nil` case never reads its element's). The general
  machinery builds a dictionary whole and assumes it ground (`dictionary.rs`, WI-860's check).
  Measured: `rule anylist(?w: List) :- true` answers with residuals reading
  `apply_domain(__domain_sub(Dictionary((), ?_, impl: List), 1), ?_)` — the condition slot holds the
  element's TYPE, unbound, at run time.

So the table is a workaround for three properties of the general machinery, not a second design.
This proposal removes the three properties and the table with them.

## 1. The rule

**A spec may declare a RULE member, and a provision implements it with clauses written in the
provision**, as it implements an operation member. `SortDomain.fill` is declared so
(`rule fill(?x)`, body-less, untyped). A goal at a spec's rule member through a dictionary is
dispatched by the RESOLVER to the provider's clauses — in place, in the current search — handing
the dictionary to the clauses' reads.

*SUPERSEDED IN PART (proposal 077.1, 2026-12-27): `fill` is declared in a sort of its own,
`SortDomainFill`. `SortDomain` declares `check` (§9), and requires `SortDomainFill`. Each block of
this proposal that holds `fill` rules is a `SortDomainFill` block, and each `fill` goal reads
`SortDomainFill`: the block of `Colour` begins `provides SortDomainFill[T = Colour] where`. The
block of a primitive type is two blocks, one for `fill` and one for `check`. A block that a sort
with a type parameter writes itself writes no `SortDomainFill` condition. The blocks below stand
as they were written.*

A sort's domain is then an ordinary provision. What the loader derives is exactly what an author
could write:

```anthill
sort Colour                                   -- unconditional: a block as well
  entity red
  entity green
  entity blue
  provides SortDomain[T = Colour] where
    rule fill(red) :- true
    rule fill(green) :- true
    rule fill(blue) :- true
  end
end

List provides SortDomain[T = List[T = T]] :- SortDomain[T = T] where      -- conditional: its block
  rule fill(nil) :- true
  rule fill(cons(head: ?h, tail: ?t)) :- fill(?t), SortDomain[T = T].fill(?h)
end
```

- **Inside the block**, `fill(?t)` is the block's own rule (§2), called with the same dictionary
  (the recursive field); `SortDomain[T = T].fill(?h)` calls through the provision's CONDITION (the
  field typed by a parameter). That is 066's rule — a provision's conditions are in scope for the
  members written in its block — extended from operations to rules. It is what `__domain_sub(?self,
  k)` hand-codes today.
- **The cases stay one clause per constructor, the constructor in the head** (YR3N7): a bound value
  selects its one clause, an unbound one matches every head in clause order.
  *SUPERSEDED IN PART (060's rewrite; user, 2026-12-22): a `fill` goal runs these clauses only for a
  variable that has no value. For a variable that has a value the goal does nothing, and it does not
  go into the value. So `fill` tests no value that a variable has: `check` is the one test (§9).
  Some types have a `fill` that gives no value: an infinite primitive such as `Int64`, a function
  type, a spec, an abstract sort. Such a `fill` leaves the variable with no value, and it leaves no
  test waiting. A value that the variable gets later is proven, or is tested before the variable
  gets it (060 §1). This note holds where §9 and open questions 9 and 10 say that `fill` checks a
  bound value, that it is the outer-type test, or that it waits.*
- **The clauses are written in the provision's block, conditional or not** (user, 2026-11-27: "we
  have rule in sort" — a provision is an anonymous sort, and a sort already holds rules; confirmed
  the same day: a provision's rules are not placed in another sort, §2). An unconditional provision
  gets a block as a conditional one does: the grammar already parses `provides X where … end`
  without conditions, and the block admits rules beside operations (§8, S2). An earlier draft of
  this bullet made an unconditional provision's members the providing sort's own rules —
  `sort Colour { … provides SortDomain[T = Colour]  rule fill(red) :- true … }`, the shape the
  je2mt / cxr5b witnesses write today with `domain` for `fill`; those witnesses move into a block.
- **A primitive's provision is written in the stdlib's source**, not in Rust.
  `Int64`'s declaration writes:

  ```anthill
  provides SortDomain[Int64] where
    rule fill(?x) :- is_int64(?x)
    rule check(?x) :- is_int64(?x)
  end
  ```

  `is_int64(?x)` holds if `?x` is an `Int64` literal, such as `3`, and of no other value.
  If `?x` has no value, it waits.
  `anthill.reflect` declares it, and `is_bigint`, `is_float` and `is_string` beside it: `BigInt`,
  `Float` and `String` write the same block over their own.
  `Bool`'s declaration writes its two cases, `rule fill(true) :- true` and `rule fill(false) :- true`.
- **A sort that defines its own domain writes its provision** — parameterised or not:

  ```anthill
  sort Box[T]
    entity nobox
    entity box(v: T)
    provides SortDomain[T = Box[T = T]] :- SortDomain[T = T] where
      rule fill(nobox) :- true
      rule fill(box(v: ?v)) :- SortDomain[T = T].fill(?v)
    end
  end
  ```

  A written provision REPLACES the derivation for its carrier; a second provision of `SortDomain`
  at one carrier is refused at load (§5.1).
  A written domain may say which of the values that its constructors build belong to the sort: over
  `entity pair(a: Colour, b: Colour)`, a `fill` whose body ends in `?a != ?b` gives the pairs of two
  different colours. This should come to mean a constructor with a proof, `entity pair(a: Colour, b:
  Colour) requires a != b` (proposal 072, not built; user, 2026-12-20). Until 072 is built a sort
  writes such a domain by hand, and an operation body that builds a value of the sort from a part
  the load cannot decide is refused at load (060, "A value the program writes").

## 2. A provision is an anonymous sort, and its rules are that sort's rules

**DECIDED (user, 2026-11-27): "rules in provision should have exactly the same semantics as rules in
an ordinary sort."** A provision is an anonymous sort — the direction 066 §5 records, "blocks as
anonymous instances — members identified by (carrier, clause, name), dispatch resolving to a
clause" — and a sort already holds rules, so a provision holds them, with nothing new in what they
mean. CONFIRMED the same day: a provision's rules are not placed in another sort — neither in the
providing sort (`List.fill`, which an earlier draft of this section said) nor anywhere else.

- **A rule written in a provision's block is a rule of the block's sort**: written there, scoped
  there. `fill(?t)` inside it names the block's own `fill`, as a rule in a sort names its sibling.
  **DECIDED (user, 2026-12-03): a head in a block always names the block's own rule.** It is not
  looked up outside the block, so a carrier's own `rule fill` takes
  none of the block's clauses. The one difference from a sort: a block's clause never adds to a
  relation outside the block. Bodies resolve names as in a sort
  (`docs/design/077-s2-rule-members.md`).
- **A body-less one is a DECLARATION** (061), exactly as in a sort: a case is written `:- true`.
- **The provision's conditions are in scope for the rules of its block, and only for them** — 066's
  rule for operations. They are those rules' declared requirements (060.1), supplied by whoever
  dispatches to them.
- **A block may hold a rule that is no member of the spec**, as a sort holds any rule (§9's
  `checkCase`). **Superseded (user, 2026-12-19, "Refuse them now"; proposal 066 §5 question 2):**
  a block holds its spec's rule members only, as it holds its spec's operations only. A helper
  rule written in it is refused at load, and is written in the sort's body. (`checkCase` is the
  derivation's own relation of `check`'s cases, not a rule a block writes.)
- **It takes no name in the providing sort.** `List` has no `fill` of its own; a rule `fill` written
  in `sort List` is unrelated to the provision's, and nothing collides (open question 7, withdrawn).
  **Superseded (user, 2026-12-18: "It should be the same."; kernel-language §8.7):** a `provides`
  line with no block takes the sort's own rules of the names its spec declares, as it takes the
  sort's own operations, and a block takes them for a member it does not write. A name written
  both in the sort and in its block is refused at load. A helper is refused in a block whatever
  its name (2026-12-19, the bullet above).
- **It is reached through the dictionary**: a goal at the spec's member with a dictionary `D` runs
  the rules of the provision `D` names (§3) — today identified by its providing sort and spec, as 066
  identifies a block (its rule 5 refuses a second block of one spec). A domain wanted as a value
  stays a typed rule cited by name (`rule colours(?x: Colour) :- true`).

So there is no member table for rules. 067 §3's collision came from filing the rule in
`SortOpsTable`, an OPERATION table keyed by short name; a block's rule stays in its block's scope.
The per-sort table's fields become readings of the provision: `fill` the block's rule; `params`,
`conditions` and the layout the provision's own (`dict_layout`); `kind` gone (derived and written
are both provisions); `reads` and `fielded` computed from the block's clauses.

## 3. Dispatch — in the resolver, as `apply_domain` does today

A goal at a spec's rule member with a dictionary `D` lowers, in the step that meets it, to the goal
of the member `D`'s `impl` provides, with `D` handed to each clause's read
(`within_requirements_goal`, as now). It is `apply_domain` generalised from one spec to any. It
starts no search of its own: the goal is replaced in place, in the same frame and substitution,
as `ho_apply` is. A rule member reached from an OPERATION body is an ordinary rule citation, run
as one (052).

## 4. A typed column is a requirement

**SUPERSEDED (060, "The rule"; user, 2026-12-22): a typed column gives its own clause no `fill`
goal.** When a program is loaded, the translation adds the goal `SortDomain[T = B].fill(?b)` at the
end of the body, or the query, that writes a typed variable `?b` which the rule head does not write.
Where a typed variable of the rule head gets a value that nothing proves, it adds the goals `narrow`
and `fillEach` (060 §3). Each added goal reads a `SortDomain`, and its dictionary comes from the
ordinary requirement machinery:

- **a concrete `T`**: built at load from the provisions, so nothing builds a dictionary from a type
  at run time (the staging invariant 060 assumes, which `domain_evidence_of_type` breaks today);
- **a `T` mentioning the clause's type parameter or the enclosing sort's**: the clause's implicit
  requirement, routed from the citation's caller as today (5G28A S2) — a rigid `X` from the caller's
  `requires` slot;
- **a `T` not pinned at load** (`?x: List`; superseded by 060.1 §9 if approved, see §5.2): a dictionary with an OPEN condition (§5.2), read off the
  value once something pins it.

A typed column needs no written `requires`: it IS the declaration of its requirement, as it is
today. 060.1's rule (a rule takes no dictionary it does not declare) is unchanged for every other
requirement.

## 5. What the general requirement machinery must learn

The three reasons the table was built, answered in the machinery instead of beside it.

**5.1 No search for a domain.** `SortDomain` is COHERENT BY CARRIER: at most one provision per
carrier, a written one replacing the derived one, a second refused at load. So `SortDomain[T = B]`
is resolved by `B`'s head — a lookup — and never by `sort_goal_with_wildcards`. A witness
(`W provides SortDomain[T = Colour]`) is refused at load: a domain is written on its carrier (open
question 5, decided 2026-11-28; an earlier wording here made the witness "an ordinary provision,
and the one source for `Colour` on every path"). The property is `SortDomain`'s alone (open
question 3) — `TypeValue` has it already, being derived-only.
**Refined (user, 2026-12-16): "One domain per sort".** A sort writes its domain for its own type
(`SortDomain[T = Inside[T = T]] :- SortDomain[T = T]`), or writes none and has the one its
constructors make. One written for one type of the sort only (`SortDomain[T = Inside[T =
Colour]]`) is refused at load: the sort's other types would have none. A written domain that
matches is chosen, and a failure beneath it is an error, not a fall to the derived one.

**5.2 Open conditions.** *SUPERSEDED, if [060.1](060.1-written-rule-requirements.md) §9 (draft,
2026-11-27) is approved: a rule's types are known at load, so no dictionary holds an open condition
and nothing builds one at run time; the `T` not pinned at load of §4's third bullet becomes the
rule's type parameter, fixed at each citation, its `SortDomain[T = T]` passed by it. Kept below as
written.* A dictionary may hold a condition not yet resolved — `SortDomain[T = ?t]` —
resolved when a member reads it, waiting while `?t` is unpinned (060 §2.3, decided). `dictionary.rs`
and WI-860's unification check must accept such a dictionary, or hold the condition as a distinct
pending sub. The table path already builds one at run time (the `anylist` residual above); what is
new is the general machinery building and checking it.

**5.3 Rows for every sort.** With every typed column a requirement, the demand gate opens for
nearly every program, so the rows are derived for every sort with a domain. The 115 ms is a
debug-build figure from before the optimized gate and the provider index (WI-20261010-ANK4X); it is
re-measured first (§8, S1). If it stands, rows are filed lazily per carrier on first lookup —
possible because §5.1 makes the lookup a function of the head.
**DECIDED (user, 2026-12-02): eagerly, for every sort.** S1 measured the rows at ~5% of a load on
the release CLI (the stdlib's +19 ms of 371, anthill-todo's +27 ms of 614), and the demand gate's
own cost goes with them; nothing is filed lazily.
**Superseded (user, 2026-12-16; built in S3b's `SortDomain` step): made at the call.** No row is
stored. The provider search makes a sort's `SortDomain` from its domain where a goal
asks for it, as a `TypeValue` is made from the type; the domain itself, `fill` and `check`, is
still the sort's code, made once at load.

## 6. What goes

- the per-sort table (*The problem*);
- the primitives' Rust derivation (§1, stdlib source);
- the written-domain special cases: a 1-ary `domain(?x)` in a sort body, its arity ladder and the
  parameterised refusal — a written domain is a provision, and its own clauses carry no typed
  column over its carrier;
- both defects of the problem's row 2, by construction;
- `anthill.kernel.domain` as a name a program writes (§9): a written goal is
  `SortDomain[T = T].check`. No primitive's provision calls it: each is written over its type's
  own test (§1).

## 7. What stays

The derived cases and their order (YR3N7, WI-743's two rules), generation by size (09E6M), the type
guard in front of the body (its form: open question 8) and the fill after it, and every answer
every row gives today — except, if 060.1 §9 is approved, the rows it
moves on purpose (its *What it costs*: a citation that leaves a type for a value to decide is
refused at load).
*SUPERSEDED IN PART (060's rewrite; user, 2026-12-20 and 2026-12-22): the type guard in front of the
body goes, and so does the fill after it. The caller proves each value that it passes, and a `fill`
goal stands at the end of the body or the query that writes the variable (060, "The rule"). The
derived cases, their order and generation by size stay. Which answers change is not counted yet (060
§10, item 3).*

## 8. Stages

| stage | what | flips |
|---|---|---|
| **S1** | MEASURE, nothing built: (a) the cost of `SortDomain` rows for every sort, on the optimized build; (b) which of `dictionary.rs`' and WI-860's checks refuse a dictionary with an open condition (not needed if 060.1 §9 is approved); (c) a census of short-name collisions in `SortOpsTable` between an operation and a would-be rule member; (d) how `TypeValue` reaches a tuple and a function type today (open question 4); (e) the rows the deep `check` in front of a body moves (open question 8) | nothing — decides §5.2's form and §5.3's lazy filing. MEASURED 2026-12-02 (`docs/measurements/077-section8/s1-2026-12-02.txt`): (a) rows for every sort cost ~5% of a load on the release CLI (the stdlib's +19 ms of 371, anthill-todo's +27 ms of 614), not 115 ms; (b) not measured, §5.2 superseded; (c) 9 sorts, all in examples/guardians, have an operation `check`, none in the stdlib; (d) a tuple's instances, `SortDomain`'s and `TypeValue`'s among them, are synthesized at the goal by `tuple_instance`, found by head, no row filed; an arrow has none; (e) the deep check moves no anthill-core row |
| **S2** | rule members in a provision's `where` block, conditional or not (tree-sitter and fastparse), each a rule of the block's own sort (§2); the member table keyed by spec member; dispatch in the resolver (`apply_domain` generalised); the derivation EMITS provisions with members, read into the old table so no answer moves | a written `provides SortDomain[…] where rule fill(…) … end` loads and answers |
| **S3** | §5.1 lookup by head, §5.2 open conditions (dropped if 060.1 §9 is approved: its S3–S4 land with this stage instead, so §5.2 is never built), §5.3 rows; typed columns resolve through the requirement machinery (§4) | row 1's witness answers one count on every path; row 2's rule loads and answers |
| **S3b** | §9: `check` derived beside `fill` from one walk of the constructors, its waiting clause (`nonvar`, §9); the outer-type test's provisions for the types with no constructors; a written `anthill.kernel.domain` becomes `SortDomain[T = T].check`; a citation at a caller's rigid without `requires SortDomain[T = X]` refused at load; a citation from an operation body trusted where the typer has the argument | §9's row 2 (`isT(true)`) answers 1; row 4's `noDict` is refused at load; row 1's junk list refused by a `check`-only column *(built in step 5; taken back, user, 2026-12-20: a column with no written type has no type, and gets no check. 060, "A column with no written type".)* |
| **S4** | delete the table (§6); primitives in stdlib source; hand-written domains as provisions, parameterised included | row 4's `Box` written as a provision answers 4 / 2 / 3 |
| **S5** | kernel-language §5.3 and §8.7 (with §9's `domain` paragraphs and C666A's admission), 066 §3 — the text agreed with the user first. *(060 §2.3 and 067 §3 stood here: 060 is rewritten and has no such section, and 067 is withdrawn. What kernel-language says of a typed column's test and of its `fill` is written with the build of 060's rewrite.)* | — |

WT8WG's items 1 (`Colour.domain` an ordinary name) and 2 (its citations moved to typed rules) do not
depend on this and can land first; its items 3 and 4 are S4 and S5.

## 9. The type test moves into `SortDomain`: the member `check`

**DIRECTION (user, 2026-11-27):** "fill need to be reengineered with threading, the same as
`anthill.kernel.domain`", and "`anthill.kernel.domain` should be moved to `SortDomain`". Drafted
with the user the same day, after WI-20261124-YFD7F's S4 question (a column that checks and does not
generate) found no check to give it. Nothing is built.

**What `anthill.kernel.domain(?x, T)` is today** (WI-742, kernel-language §5.3). A builtin that asks
whether the value's CARRIED type conforms to `T`. The carried type is read off the value's outer
constructor and the fields that fix a parameter; the value is never walked. It is three-valued:
holds, refuted, or waits while `?x` is unbound or a side is a type variable, and an answer it still
waits in is conditional. At a type mentioning a variable it READS the variable off the value:
`domain([1, 2], List[T = ?t])` binds `?t = Int64`, which is what ties two columns of one head. It is
not the superseded `<Sort>.domain` value face; the two share a word. Its uses:

- the guard `__domain_guard(?x, B)` in front of a typed column's body (the same builtin; a ground
  value whose carried type stays open passes);
- the WHOLE check of a typed column with no fill — a function type, a spec, an abstract sort, a
  bound that states a requirement — and of a typed query variable's;
- an infinite primitive's `fill` (`Int64`, `BigInt`, `Float`, `String`: the waiting check);
- written by a program, qualified or under `import anthill.kernel.*` (seven test files).

**MEASURED 2026-11-27** (release CLI on c9d251abc; each a probe, not kept):

1. **It is shallow.** `domain(cons(head: 5, tail: "junk"), List[T = Int64])` and
   `domain(cons(head: 5, tail: ["s"]), List[T = Int64])` HOLD; `domain(cons(head: "s", tail: [7]),
   List[T = Int64])` is refuted. A written column refuses the junk list only through its FILL, which
   walks a bound value constructor by constructor (the head decides the mode, YR3N7).
2. **It carries no instance.** In `sort Wrap[T]`, `rule isT(?x) :- anthill.kernel.domain(?x, T)` cited
   as `Wrap[T = Bool].isT(true)` answers NOTHING — at a concrete instance, no rigid involved — where
   the typed `rule el(?x: T) :- true` cited the same way answers 1. Through `op[X](v: X)` at
   `X = Bool`, `v = true`: 0. Open (`Wrap[T = X].isT.takeN(9)`): `relation_floundered(domain(Var,
   T))`. The goal's `T` is never replaced by the citation's instance: it is compared as written.
3. **At a rigid it checks nothing against the rigid.** `has[X](v: X) = Wrap[T = X].el(v)…` answers 1
   with and without `requires SortDomain[T = X]`: the guard reads the type off `v`, and compares `v`
   with its own type.
4. **A fill at a rigid without the dictionary loads, and fails when it runs.** `noDict[X]() =
   Wrap[T = X].el.takeN(9).length()` and the nested `rule ll(?w: List[T = List[T = T]]) :- true`
   cited as `Wrap[T = X].ll` load clean and raise `relation_floundered(__domain_guard(Var, Var),
   apply_domain(Var, Var, Var))` at `X = Bool`. With `requires SortDomain[T = X]` they answer 2 and
   7. (kernel-language §5.3 says so: "with neither, the bound keeps §2's ladder"; and its *Not
   reached*: "a bound at the caller's own type parameter `A` is checked only where the caller holds
   `requires SortDomain[T = A]`".)
5. **A check-only column cannot be built from it.** YFD7F's S4 prototype gave a concrete inferred
   column the waiting `domain` check and no fill: `firstX(5, cons(head: 5, tail: "junk"))` still
   answered 1 (row 1), and the bound alone moved 15 anthill-core rows (recorded on the ticket).
6. **A flexible variable is read off the value correctly** — today through the table's run-time
   dictionary, §5.2's open condition: over `rule ll(?w: List[T = List[T = ?t]]) :- true`,
   `ll([[?a], [red()]])` answers `?a = red`, `?a = green`; `ll([[], []])` is definite (no element
   is read); `ll([[?a]])` is conditional, waiting on the element's domain.

**The rule.** `SortDomain` gets a second rule member, `check`, beside `fill`, through the same
dictionary:

```anthill
sort SortDomain
  sort T = ?
  rule fill(?x)                  -- ?x is filled with a T: one answer per value
  rule check(?x)                 -- ?x is a T: a bound value is walked, an unbound part waited on
end

List provides SortDomain[T = List[T = T]] :- SortDomain[T = T] where
  rule fill(nil) :- true
  rule fill(cons(head: ?h, tail: ?t)) :- fill(?t), SortDomain[T = T].fill(?h)
  rule check(?x) :- nonvar(?x), checkCase(?x)
  rule checkCase(nil) :- true
  rule checkCase(cons(head: ?h, tail: ?t)) :- check(?t), SortDomain[T = T].check(?h)
end
```

*SUPERSEDED IN PART (proposal 077.1; user, 2026-12-29): `check` has three parameters,
`check(?x, ?rest, ?open)`. `?open` is the list `?rest`, with the parts of `?x` that have no value
put in front of it. If `?x` has a value, a goal `SortDomain[T].check(?x, ?rest, ?open)` runs the
`check` rules of `T`. If `?x` has no value, the goal puts one `SortDomainTask` in front of
`?rest`, with `?x` and the `SortDomain` of `T`, and the test waits until `?x` has a value. So a `check` rule writes no
goal `nonvar(?x)`, and `checkCase` is not needed. The block of `List` becomes:*

```anthill
List provides SortDomain[List[T]] :- SortDomain[T] where
  rule check(nil, ?rest, ?rest) :- true
  rule check(cons(?h, ?t), ?rest, ?open) :-
    SortDomain[T].check(?h, ?ot, ?open), SortDomain[List[T]].check(?t, ?rest, ?ot)
end
```

*`Int64` writes `rule check(?x, ?rest, ?rest) :- is_int64(?x)`, and `Bool` writes
`rule check(true, ?rest, ?rest) :- true` and `rule check(false, ?rest, ?rest) :- true`. `narrow`
runs the `check` with `[]` for `?rest`, and gives its `?open`. The blocks and goals of this
proposal that write `check` with one argument stand as they were written.*

- **A type is its check** (user, 2026-12-20). "`v` is a `T`" means that `SortDomain[T].check(v)`
  holds. It means the same when the program is loaded and when it runs. Where a program writes a
  value at a typed position, the load runs the check on it. If the check holds, the value is proven.
  If it fails, the load refuses the program. If it waits on a variable, the value has no proof
  there, and the program narrows it (060, "The caller proves what it passes").
- **The cases are `fill`'s, the constructor in the head** (`checkCase`'s), so a bound value selects
  its one clause and none is proposed to it and refuted. The derivation emits `fill`, `check` and
  `checkCase` from one walk of the constructors (§1). `checkCase` is a rule of the block and no
  member of the spec (§2).
- **`check` WAITS where `fill` GENERATES, by ordinary semantics** (§2: a block's rules mean what a
  sort's do). kernel-language §8.3: a clause whose body asks `nonvar` of an unbound variable of its
  caller does not run while it is unbound; it is asked again after the caller's remaining goals,
  and its answer is conditional if nothing has bound it. `check`'s one clause is such a clause, and
  the recursion goes through `check`, so each level waits on its own open part: at
  `List[T = Bool]`, `check([?a, true])` checks `true` and waits on `?a`; `check(?l)` waits whole.
  MEASURED 2026-11-27, the same shape over a plain list (`rule chk(?x) :- nonvar(?x), cs(?x)`,
  `cs(nil)`, `cs(cons(head: ?, tail: ?t)) :- chk(?t)`): `chk([1, 2])` is true; `chk(?l)` is
  conditional, its residual `nonvar(?l), cs(?l)`; `rule later(?l) :- chk(?l), ?l <=> [1, 2]` is
  definite, `?l = [1, 2]` — the waiting clause ran once the later goal bound it; `rule partial(?l)
  :- chk(?l), ?l <=> cons(head: 1, tail: ?t)` is conditional on the open tail. An earlier draft of
  this section stated the waiting at §3's dispatch instead, which would have given `check` a
  semantics no rule in a sort has.
- **`narrow` runs this `check`** (060 §3; user, 2026-12-22). A value that nothing proves is tested
  by the goal `SortDomain[T].narrow(?v, ?x, ?open)`, which runs the `check` of `T` on the value of
  `?v`. `?x` gets the value only if the check holds. Where the check waits on a part that has no
  value, `narrow` also puts that part into the list `?open`, with the `SortDomain` whose `check`
  waits on it. `SortDomain.fillEach(?open)` runs the `fill` of that `SortDomain` on each such part.
  `narrow` has no clause written in Anthill: it is given for every type, as `check` and `fill` are.
- **A primitive's `check` is a rule that its declaration writes** (§1): `Int64`'s block reads
  `rule check(?x) :- is_int64(?x)`, as its `fill` does. `Bool`'s is `List`'s shape, with
  `checkCase(true) :- true` and `checkCase(false) :- true`.
- **Its dictionary is threaded as `fill`'s (§4)**: built at load at a concrete type; the citation's
  instance at a sort's parameter (row 2's `T`); the caller's `requires` slot at a rigid; an open
  condition (§5.2) at a type not pinned at load, read off the value once a part pins it (row 6). A
  value pins only a FLEXIBLE variable — a rule's own. A rigid is never read off a value (row 3's
  mistake). *Superseded with §5.2, if 060.1 §9 is approved: no value pins a type variable. Row 6's
  `?t` is then fixed at the citation — by the argument's type where the typer has one
  (`ll([[?a], [red()]])`) — and `ll([[], []])`, which fixes it by nothing, is refused at load
  (reasoned from 060.1 §9 item 2, not run).*
- **`Fillable` is removed** (user, 2026-12-19: "In such case, we should remove Fillable"). A call
  through a `Fillable` requirement was never dispatched, and every type's `Fillable` was its own
  domain. `fill` and `check` are both `SortDomain`'s. A generator supplied from outside the type
  is a rule of a spec its author declares.
- **A written domain's `check` is derived from its `fill`** (user, 2026-12-10). A written domain
  may list fewer values than its type has, and a typed column then answers only those: over
  `provides SortDomain[T = Colour] where rule fill(red) :- true  rule fill(green) :- true end`,
  `rule all(?x: Colour) :- true` answers `red` and `green`, and a goal `all(blue)` is refused at
  load: the load runs the check on `blue`, and it fails. Each
  clause of `fill` gives a clause of `checkCase` with the same head, and its `fill` goals become
  `check` goals; a rule of the block that `fill` reaches gets a twin the same way. So
  `check(blue)` fails and `check(red)` holds: `check` and `fill` agree on every value. A block
  may write its own `check` instead. Not taken: a `check` from the type's constructors, under
  which `check(blue)` holds and `fill` refutes it; and a block that must write `check` itself.

**What each use becomes:**

| today | under §9 |
|---|---|
| a written `anthill.kernel.domain(?x, T)` | `SortDomain[T = T].check(?x)`, `T` threaded: row 2's `isT(true)` answers 1 |
| the whole check of a typed column with no fill | that type's `check`, if the type provides `SortDomain`: a tuple gets one from its components (open question 4). A function type, an interface type and a sort with no constructors that writes none provide no `SortDomain`, and a test at such a type is refused at load (proposal 077.1; open question 9) |
| a typed query variable `?x: T` | as a typed column |
| an infinite primitive's `fill` | the rule that the type's declaration writes, `rule fill(?x) :- is_int64(?x)` for `Int64` (§1); its `check` has the same body |
| the guard `__domain_guard` in front of a body | nothing in the callee: the caller proves each value it passes, and a value that nothing proves is refused at load, where the program narrows it (060, "The caller proves what it passes"; user, 2026-12-20 and 2026-12-21). The `check` runs where a typed variable takes a value that nothing proves, before the variable gets it: at an untyped column of a goal of the body, or at `<=>` with a value that has no proof (060, "The rule", item 1; user, 2026-12-21). Until that is built, open question 8's design is what runs |
| the residual `domain(?_, Int64)` | the waiting clause's body (`nonvar(?_), checkCase(?_)`, as measured above), or a primitive's own test (`is_int64(?_)`) |

**A goal at a rigid is a requirement.** A rigid `X` has no value at run time; what knows its domain
is the dictionary its caller hands. So a `fill` or a `check` at `X` is a requirement on `X` — 065's
rule for `TypeValue`, applied to `SortDomain`: declared on the signature, never inferred, handed in
by the citation. A citation at the caller's rigid `X` whose enclosing signature does not hold
`requires SortDomain[T = X]` is a load error at the citation, naming that clause (row 4 today: a
run-time flounder). This is kernel-language §5.2's refusal of a forwarded rigid, applied to the typed
column's own requirement (§4); today that requirement is not held to it. Two consequences:

- **A value the typer has at `X` needs no check.** An operation parameter `v: X`, a part of one, a
  typed call's result conforms by type preservation, so its column is TRUSTED — WI-20261124-YFD7F's
  `__trusted` slot, extended to a citation from an operation body (that ticket's S2 left it out).
  So `has[X](v)` keeps loading without the requirement, and runs no check. Only a column the call
  leaves OPEN (generation) or hands a value the typer does not have at `X` (a downcast from a wider
  type) needs the dictionary.
  *WITHDRAWN in part (user, 2026-11-27; 060.1 §8.18): trusted always WRAPS the dictionary, as
  YFD7F delivered it, so `has[X](v)` runs no check but does need `requires SortDomain[T = X]` —
  the dictionary is also what names `X` to a goal over a parametrized relation (060.1 §8.16).
  "Needs no check" stands; "keeps loading without the requirement" does not.*
  *SUPERSEDED IN PART (060's rewrite; user, 2026-12-20 to 2026-12-23): every column is trusted now.
  "Trusted" means that the load has typechecked the value which the citation passes (060 says
  "proven"). A citation that passes a value which the load has not typechecked is refused at load
  (060 §3). So no slot marks a column as trusted, and the rule that is called runs nothing for its
  columns. "Needs no check" stands, and so does "does need `requires SortDomain[T = X]`": each
  citation passes the `SortDomain` of the type that it fixes (060 §7). The `SortDomain` does not
  name `X` to a goal over a parametrized relation: a goal at a type parameter of its own clause is
  refused there (060 §4, the third example; 060.1 §10, row 6).*
- **A generic operation that fills or checks at `X` is callable only at a type with a `SortDomain`.**
  The requirement on its signature says so where it is called.

**The real case** is 067 §4's solver written once over any collection
(`docs/brainstorms/fillable-collection-landscape.md` §4): `sort Sat[C] requires
PersistentCollection[C = C, Element = Bit]` with `rule model(vs: C)`, whose guard and fill are both
at the rigid `C`. Cited at `Sat[C = Bag[T = Bit]]`, the dictionary is built at the citation; cited
from `solveAny[C2]()`, it is `solveAny`'s `requires SortDomain[T = C2]`, or a load error.

**What it gives.** YFD7F's S4 becomes buildable: an inferred concrete column gets `check` and no
`fill`, so a value from a query is checked where it enters (row 1's junk list refused) and nothing
generates — the 33 rows the fill moved stay as they are.
*SUPERSEDED (user, 2026-12-20; 060, "A column with no written type"): a column with no written type
has no type, and gets no check. A rule that passes such a column to a typed position is refused at
load.*

## Open questions

1. ~~A body-less `rule fill(red)` in a `where` block.~~ **SETTLED by §2's decision:** it is a
   declaration, as in a sort, and a case is written `:- true`. (Measured: a probe's body-less
   `rule boxCase(?t, nobox())` answered nothing. 060 §2.3 and 060-implementation print the derived
   cases body-less, and are corrected with S5.)
2. ~~**Rounds.**~~ **MOVED to [076](076-goal-scope-in-the-search.md) §6 Stage D** (draft, with
   the user, 2026-11-27). Which branch the search restores next is a question for the search
   machine, not for a spec member. A branch over budget is DEFERRED to the next level instead of
   dropped, so nothing is built twice: `Nat` becomes linear (the measured table of rounds against
   depth-first moved there), each proof is found once, and the order is today's. The agenda that
   keeps deferred branches is a mechanism of its own. Generation by size is its first policy,
   declared on the spec member `SortDomain.fill` (076 open question 11), so `fill` is an ordinary rule (§2) and no sort is
   special. The user's objection (rounds make the fill a rule with a generation of its own) is
   answered there. So is "a general fair combinator in goal position, set aside as too large": on
   076's agenda it is a flag on a scope (076, open question 11).
3. **Coherence by carrier (§5.1).** `SortDomain`'s alone, or a property a spec declares?
   **DECIDED (user, 2026-11-28; first recorded as taken as agreed, then confirmed):
   `SortDomain`'s alone,** stated in the spec text. One spec needs it now; `TypeValue` has it by
   being derived-only. A declaration any spec may write is a language feature with a syntax of
   its own, for when a second spec needs it.
4. **Tuples.** A tuple has no sort to carry a provision (065 §2 step 2 is open), and its domain is
   built from its components' today, with written `SortDomain` at a tuple refused (HWD8A). Which
   provider answers `SortDomain[T = (Colour, Size)]` — a builtin one, or `NamedTuple`'s?
   **DECIDED with question 9 (user, 2026-11-27): one derived provision per tuple SHAPE that
   occurs**, as the loader derives one per sort; it is built from the components' dictionaries,
   as a tuple's domain is today, and found by head (§5.1), the head being the shape. A written
   `SortDomain` at a tuple stays refused (HWD8A): coherence by carrier allows one provision, and
   the derived one holds the place. S1 measures (d): how `TypeValue` reaches a tuple and a
   function type today — if it already derives per shape, `SortDomain` reuses that derivation.
5. **Where a written domain may stand.** On its carrier only, or a witness sort too (`W provides
   SortDomain[T = Colour]`, the je2mt / cxr5b rows)?
   **DECIDED (user, 2026-11-28): on its carrier only.** The carrier is the type a provision is
   about (the `Colour` of `SortDomain[T = Colour]`); a witness sort is another sort the
   provision is written in (`W`), as `sort Descending provides Ord[T = Int64]` is for an order.
   An order has witnesses because a type has several orders and a caller picks one by name; a
   type has ONE domain, and its dictionary is also what names the type (060.1 §8.16), so `W`'s
   provision could not stand beside `Colour`'s own — it would replace it for every user of
   `Colour`, from a sort `Colour` never mentions. So `sort W … provides SortDomain[T = Colour]`
   is refused at load (the user: "second program will be discarded"), and a program that wants
   only `red` declares a sort of its own with that value, a different type. The je2mt / cxr5b
   witness rows are rewritten onto the carrier, or become rows of the refusal.
6. **The spec's side: a declared rule, or an operation returning a `Relation`?** **DECIDED IN
   PRINCIPLE (user, 2026-11-27): "in theory it should not be difference between rule and operation
   which return relation."** A rule IS an operation returning a `Relation` — 052's title ("rules as
   stream-valued operations"), whose status still lists "operation/relation shared-name syntax" as
   open. The equivalence has two directions: a rule cited by name is a `Relation` value (052,
   delivered); and a `Relation` value in goal position is the rule's goal, run in place with the
   dictionaries its citation carries (MISSING, measured below). So a spec member declared `rule
   fill(?x)` and one declared `operation fill() -> Relation[T = (x: T)]` are one member, and a
   provider implements it in either spelling. The general statement belongs to 052; this proposal
   uses it. The record that led here: the user asked
   (2026-11-27) why `fill` cannot be an operation that returns a relation and works exactly as a
   rule. MEASURED the same day: with `rule apply1(?p, ?x) :- ?p(?x)`, `apply1(colours, ?x)` — the
   rule's NAME passed as a value — answers `red`, `green`, `blue`, run in place (`ho_apply`); but
   `apply1(D.pick(), ?x)`, where `operation pick() -> Relation[T = (x: Colour), E = {Error}] =
   colours`, loads clean and answers NOTHING, with no error: `ho_apply` takes a predicate name, and
   a `Relation` value is quietly no predicate. With one change — a `Relation` applied in goal
   position runs its rule in place, with the dictionaries its citation carries — `SortDomain`'s
   member could be an ordinary operation, dispatched by the ordinary operation machinery, whose
   provider cites its block's rule (§2), and §3's resolver dispatch would not be needed. Unknown:
   whether a citation's dictionaries reach the clauses through an applied `Relation`; the cost of an
   evaluator call per dispatch through a passed dictionary. The silent empty answer is a defect
   either way.
   **SPELLING DECIDED (user, the same day): the declared rule**, "if declared rule is better to
   maintain". It is: `SortDomain.fill` is declared so already (it was `Fillable.fill` when this was decided); the resolver already replaces a fill
   goal in place (§3), so generalising it touches one dispatch site; the operation spelling would
   need the missing direction AND an evaluator call per dispatch through a passed dictionary — an
   eval→SLD crossing on the hottest path a fill has. The equivalence stays the principle, for 052 to
   state; its missing direction is not built here.
7. ~~**A derived member beside an author's rule of the same name.**~~ **WITHDRAWN with §2's
   correction (user, 2026-11-27).** The question came from §2's earlier draft, which made a
   provision's rule a rule of the providing sort, `S.fill`: a derived member and an author's
   unrelated `fill` in `S` would then share one name, and the decision taken on it was a load refusal
   of the author's rule (the `<Sort>.induction` precedent). A provision's rules are its own sort's
   (§2), so `S` has no `fill` of its own, an author's rule `fill` in `S` is unrelated and nothing is
   refused, and a citation `S.fill` does not cite the domain. A domain wanted as a value stays a typed
   rule cited by name (`rule colours(?x: Colour) :- true`).
8. **The guard in front of a body (§9).** `__domain_guard` is shallow today, so a body never runs
   on a value of the wrong type: `add(2.5, 1, ?y)` under `?x: Int64` faulted before the guard
   stood there (WI-742). Under §9 it is either the deep `check` — a walk at entry, which YFD7F's
   trusted slot drops inside the typed program, so a call inside pays nothing — or the outer-type test,
   shallow as today, the deep check left to `fill` after the body. Which?
   A note of the review of 2026-11-27 said here that a `fill` after the body is every typed
   rule's last goal, so 076 Stage C's last-call elision never applies to a typed recursion.
   WITHDRAWN the same day, on reading WI-20261124-YFD7F: a trusted call drops the column's guard
   and its fill from the opened body (that ticket's S3), so the recursive call inside a typed
   program is its last goal; only the ENTRY call, handed the plain dictionary, keeps a fill
   behind its body — one scope, not one a level. So this question concerns the entry call
   alone. And 060.1 §8.18, decided: a trusted column still passes its dictionary.
   **DECIDED (user, 2026-11-27): a trusted call runs nothing; a call that is not trusted runs the
   deep `check` in front of its body and the `fill` after it.**
   **SUPERSEDED IN PART (user, 2026-12-20; 060, "The caller proves what it passes").** No check is
   run on a value in front of a body. A call that passes a value which nothing proves is refused at
   load, and the program narrows the value, `SortDomain[X].narrowAndFill(?x, ?y)`. A call that passes a proven
   value runs nothing, as a trusted call does. A call that passes a new variable runs no `check` and
   no `fill` in the rule that it calls. The translation adds the `fill` goal at the end of the body,
   or the query, that writes the variable (060, "The rule", item 2; user, 2026-12-22). A `fill` goal
   does nothing for a variable that has a value, and it does not go into a value. The `check` runs
   where a typed variable takes a value that nothing proves, before the variable gets it (user,
   2026-12-21). The amendment of 2026-12-10 stays in this form: in front of each cut, the
   translation adds a `fill` goal for each typed variable that a goal written before the cut has
   (060, "A cut"; user, 2026-12-22). No `check` runs there: the value is proven. What follows
   describes what is built, until the new rule is.

   | the call | what runs for the typed column |
   |---|---|
   | trusted (the caller passes `__trusted(d)`, YFD7F) | nothing: no check, no fill |
   | not trusted (the caller passes the plain `d`) | `check` in front of the body, `fill` after it |

   The compiled form of a call that is not trusted, the typed rule still an untyped one with
   goals added: `f(?x, ?y) :- check(?x), check(?y), <body>, fill(?x), fill(?y)`.
   - **`check` in front never generates** (§9): its one clause asks `nonvar` first, so a bound
     part is walked and an unbound part waits; nothing is offered to an unbound variable.
   - **`fill` stays AFTER the body**, and that is why it is there (the user's example): in
     `rule f(?x: Int64, ?y: Int64) :- (?x <=> 1) | p(?y)`, a fill in front would generate
     integers for `?x` and test each against `<=> 1`; after the body `?x` is already 1.
   - **Why the check is deep and in front:** everything inside the body is passed on as trusted,
     so this is the one place a mistyped inner part is stopped — `cons(head: 5, tail: "junk")`
     passes a shallow guard, and `"junk"` would reach trusted callees unchecked until the
     `fill` refutes it after the body (reasoned from the two designs, not run).
   - **Its cost, and where it falls.** A bound value is walked twice at a call that is not
     trusted (the check, then the fill), once today. That is no cost to a trusted call, which
     is nearly every call inside a typed program. The calls YFD7F's evidence rule leaves on
     the plain dictionary though they are inside the program — a citation from an operation
     body, a clause holding a cut, a goal under `not` or a quantifier, a construction with a
     variable — are made trusted by EXTENDING THE EVIDENCE RULE, not by weakening what a call
     that is not trusted does; the double walk is then left at a true entry, once per value
     coming in.
     **AMENDED (user, 2026-12-10): not a clause holding a cut.** No call in such a clause is
     trusted, a call whose value the clause has established included. The callee runs its
     `check` in front and its `fill` after. Trust would move the callee's `fill` past the cut:
     over `rule pair(?m: List[T = Bool]) :- ?m <=> [?, ?]` and `rule firstPair(?l: List[T =
     Bool]) :- pair(?l), !`, `firstPair(?l)` answers `[true, true]` alone, and trusted it would
     answer all four lists. The `check` there is redundant, so a bound value is walked twice.
     S3b's census found 3 such calls, all in tests (`docs/design/077-s3b-check-member.md`, C1).
     A third kind of slot, which skips the `check` and keeps the `fill`, is not built.
     **AMENDED (user, 2026-12-10): two more kinds are trusted.** A call whose bracket fixes the
     callee's bound at the type its argument is established at: `Wrap[T = Bool].el(true)`, over
     `rule el(?x: T) :- true` in `sort Wrap[T]`, where `true` is a `Bool`. And a constant or a
     construction with no variable, typed at load as a literal is: `p(red)`, `p(wrap(v: 1))`.
     S3b's census found 234 and 357 such calls, both kinds larger than three of the four above.
     **AMENDED (user, 2026-12-11): a call that is not trusted runs what its argument needs when
     the call starts.** A complete argument runs the `check` alone: a `fill` after the body would
     walk again what the `check` walked (`only_lp([…])` costs 10 steps per product, not 20). A
     block's own `check` then decides alone: where `Two`'s `check` holds every `Two` and its
     `fill` lists `ta`, `twoCol(tb)` holds. An unbound argument runs the shallow guard in front,
     not the `check`, and the `fill` after it: a waiting `check` would walk again each value the
     `fill` generates (`cl(?l)` costs 931 steps for 40 lists, not 344). A query's typed variable
     keeps the guard too. A partly bound argument runs both. Each choice is per column, at the
     call, as trust is: not the one-walk form withdrawn below
     (`docs/design/077-s3b-check-member.md`, S3b.4).
   - **Rows move:** a mistyped value is refused before the body, so a row that faults or
     answers today may refuse (YFD7F's S4 prototype moved 15 anthill-core rows on the bound
     alone). The count is S1's.

   On the way, and set aside: the same decision was first agreed, then reopened on the
   user's objection that a deep check at each rule slows everything down — an objection to a
   check at EVERY call, which this is not; and a form with one walk (the bound parts in front,
   the unbound after) was withdrawn, since after the body `fill` cannot know what `check`
   walked, so it is not a compilation to untyped goals but new machinery in the search.
9. **A type with no constructors (§9).** A function type, a spec, an abstract sort: a `SortDomain`
   provision each, whose `check` is the outer-type test and whose `fill` waits ("EVERY type has one",
   `reflect.anthill`, user 2026-09-25) — or the outer-type test called directly where such a column
   stands, with no dictionary?
   **DECIDED (user, 2026-11-27): a provision each; the outer-type test called directly with no
   dictionary is dropped.** Two decisions of the same day need a dictionary at every typed
   column: trusted always wraps one (060.1 §8.18 — "trusted with no dictionary is not
   representable"), and it is what names the type to a goal over a parametrized relation (060.1
   §8.16).
   *SUPERSEDED IN PART (060's rewrite; user, 2026-12-20 to 2026-12-23): the decision stands, and
   both of its reasons go. The first: every call is trusted now. The load has typechecked each value
   that a call passes, and a call that passes another value is refused at load (060 §3). So no call
   carries a mark, and nothing wraps a dictionary. The second: a goal does not take its type from
   the `SortDomain` that a citation passed (060 §4; 060.1 §10, row 6). What needs a provision at
   every type is this: the goals that the translation adds read a `SortDomain`. They are a `fill`
   goal, for a typed variable that no rule head writes, and `narrow`, for a value that nothing
   proves (060, "The rule"). With a provision at every type, such a goal has one whatever the type
   is, and nothing asks, while the program runs, whether a type has a domain (user, 2026-12-19).*
   An abstract sort and a spec type have a sort, so the provision is derived as any
   sort's; with no constructor to walk, `check` and `fill` are both the outer-type test, which
   waits on an unbound value and generates nothing. A function type has no sort and gets one
   derived provision per shape that occurs, as a tuple does (question 4), its members the
   outer-type test. A generic operation holding `requires SortDomain[T = X]` is then callable
   at every `X`.
   **REFINED (user, 2026-12-05): at a spec its providers implement (`Set`), the test is deep
   and `fill` waits.** `check` at `Set[T = X]` holds for a value whose sort provides `Set`. The
   value is checked by that sort's own domain, at the type the provision maps `Set[T = X]` to
   (`HashSet[T = X]`), built from the passed `SortDomain[T = X]`. It is one dispatch on the
   value, as `Set.contains(s, x)` is dispatched on `s`, and it checks the elements too. A
   shallow test (the value's sort provides `Set`, its elements unread) would let a set of
   strings pass a `Set[T = Int64]` column, against 060.1 §9 item 5. `fill` on an unbound value
   waits and generates nothing: a later load may add a provider, and two providers hold one set
   in two forms. Built in S3b. Today no `SortDomain` exists for `Set`, and a `Set[T = Int64]`
   column answers nothing for a `HashSet` value (WI-20261127-V69PS, 2026-12-05).
   *SUPERSEDED (proposal 077.1, 2026-12-27): a type at which no value can be tested provides no
   `SortDomain`. Such types are a function type, an interface type such as `Set`, and a sort with
   no constructors that writes no `SortDomain` block. Each provides `SortDomainFill`, whose `fill`
   gives no value, and a test at such a type is refused at load. So no `check` is the outer-type
   test, and the deep test of 2026-12-05 is not built. A spec such as `Additive` is no type of a
   rule's variable. What this decision was for stays true: a typed variable of any such type is
   valid, and nothing asks, while the program runs, whether a type provides a `SortDomain`.*
10. **The member's name (§9).** `check`, or another (`conforms`, `member`)? `fill` already checks a
    bound value; the new member is the one that never generates. The name collides with no sort's
    own rule (§2): it names a member of `SortDomain`, and `checkCase` a rule of each block.
    **DECIDED (user, 2026-11-28: "check - agree"): `check`.** It pairs with `fill` and is the
    word §9 and the decisions of 2026-11-27 already use.
