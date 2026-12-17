# 077 S3 with 060.1 §9 S3–S4 — the plan and its questions

Status: drawn 2026-12-03 (WI-20261127-V69PS, WI-20261127-DAPCN), against the code on 56e9873fc,
the rows below measured there. Its three questions decided by the user the same day (below), and
written into 060.1 §8.13, §8.24 and §8.25. S2's plan: `docs/design/077-s2-rule-members.md`.
S3.1 built the same day: what landed, what it measured and where it left the plan are in
"S3.1 — built", at the end. S3.2 built the same day: "S3.2 — built", after it. S3.3 built
2026-12-04: "S3.3 — built"; its kernel-language text agreed with the user and written the
same day (§5.3). S3.4 measured and built 2026-12-05. S3.5 built in five steps: S3.5a and S3.5b
2026-12-06, S3.5c 2026-12-06 to 2026-12-07, S3.5d 2026-12-08 (commit 5c4fd610c), S3.5e 2026-12-09
(commit 93213a999), each with its kernel-language text agreed with the user. Each step's record is
its section below, in order. The five slices of S3 are built. Next: 077 S3b (the `check` member,
proposal 077 §9), then S4 and S5; 060.1 §9 S5 (the text).

## What the stage owes

By the order the user set (077's status line), 060.1 §9's S3 and S4 land with 077's S3.

- **077 S3** (§4, §5.1, §5.3). A `SortDomain` is found by its type's head, never by a search. The
  `SortDomain` and `Fillable` rows are derived for every sort, eagerly (decided 2026-12-02). A
  typed column takes its dictionary from the requirement machinery. Flips: the problem's row 1 (a
  domain answers one count on every path) and row 2 (`declaredSD` loads and answers).
- **060.1 §9 S3** (items 3, 4 and 6; §8.16, §8.17, §8.20). A relation of facts is parametrized,
  each fact filed under its type, and a goal selects its facts by type in the tree. Every citation
  of a typed column passes its `SortDomain`. The type variable of an unfilled head slot is created
  as an operation's is. Flips: `tag[T = Int64]` answers `wrap(1)` alone through the selection;
  `res: List[T = x.T]` in a rule head loads.
- **060.1 §9 S4** (item 5; §8.23, §8.24). Nothing is read off a value. A citation at a caller's
  parameter the caller holds no `SortDomain` for is refused at load. Flips: measurement 3's rows
  refused, and answering 1 with `requires SortDomain[T = A]` (32 rows).

Already done by S2, so off the list. Measurement 2's `tagV(?x)` is refused at load
(`a_written_query_that_leaves_a_column_open_is_refused`). A citation that fixes `?t` at `Int64`
answers `wrap(1)` alone (`viaOther`) — through the column's check, not yet through a selection.
Measurement 4 (`Wrap[T = Bool].isT(true)` answers 1) is in both tables; it needs the `check`
member, so it lands with 077 S3b.

## What exists today (cited from the code, measured on 56e9873fc)

- **Rows on demand.** `sort_domain_derive::run` (`kb/sort_domain_derive.rs:50`) files a sort's
  `SortDomain` and `Fillable` rows only when a written requirement names one of the two
  (`typing::any_requirement_names_one_of`, `typing/projection.rs:4005`). A rule's guard does not
  count. MEASURED: 077's row 2 — `rule declaredSD[A](?w: List[T = A]) :- SortDomain[T = A], ?w
  <=> [?]`, cited `declaredSD[A = Colour](?w)` — is refused twice: "no impl provides
  `SortDomain`", then "expected a requirement of `SortDomain` the clause declares … A call at a
  concrete type needs no requirement".
- **The witness.** `sort W { entity w  provides SortDomain[T = Colour]  rule domain(?x) :- ?x <=>
  red() }` loads. MEASURED: a typed column `?x: Colour` answers 3 values, `?x: W` none, and a
  `requires SortDomain[T = X]` at `Colour` answers 1
  (`wi_je2mt_provision_at_its_carrier_test::a_witness_of_sort_domain_is_its_carriers_domain`).
  077 question 5 refuses the witness.
- **A typed column's dictionary.** `install_typed_head_domain_goals` (`typing/rules.rs:975`). For
  a ground bound, the dictionary is built at load from the table (`ground_domain_dictionary` →
  `sort_domain_route`, `typing/relation.rs:3590`). For a bound with a variable, the clause gets
  `apply_domain(?d, ?x, B)` and the read `find_dictionary(SortDomain, SortDomain, ?x, out: ?d)`
  (`implicit_domain_goals`, `rules.rs:1386`). A citation routes the column's whole dictionary
  where `route_goal` (`typing/rule_goal_routes.rs:1400`) builds one. Otherwise `apply_domain`
  builds it from `B` when the goal runs, reading the value's type (`domain_evidence_of_type`,
  `resolve.rs:10332`). S1 (2026-11-28): 70 rows run so with the type fixed at the citation — 36
  through a marker that routes the clause's other reads, 34 through a goal no load typed (§8.24).
- **Facts.** One discrimination tree holds every clause head (`KnowledgeBase::discrim`,
  `kb/mod.rs:1519`; its keys `kb/discrim.rs:31`). A fact's type is stored nowhere. S2 leaves a
  goal over a relation of facts alone (`relation_of_facts`, `typing/rule_constraints.rs:4375`).
  MEASURED: `holder(h: ?x)` reads both of `holder`'s facts, `wrap(1)` and `wrap(red)` (S2's row
  `a_goal_over_a_relation_of_facts_is_left_to_s3`). §9 item 6's `rule some[T]() :- SortDomain[T
  = T], holder(h: ?w)` is refused: "`T` is the type of no head column". `Holder[E =
  T].holder(h: ?w)` is refused: "a companion receiver's type bracket is not read here … a
  constructor in a rule body … takes none".
- **Unfilled slots.** A written `?t` and an unwritten slot are flexible in the body. MEASURED:
  `rule pinT(?x: Wrap[T = ?t]) :- ?x <=> wrap(v: 5)` and `rule pinL(?x: List) :- ?x <=> [1]`
  load and answer. `?y: List[T = x.T]` in a rule head is refused: "unresolved type name 'x.T'".
  Item 3 makes both bodies a load error. S1 did not measure what that moves.
- **A tuple** has no rows: `tuple_instance` (`typing/synth.rs:1288`) builds its `SortDomain` at the
  goal, found by its head (077 S1 (d)). An arrow has none (077 S3b's).

## The plan

Five slices. Each has rows that drive its capability, with back-outs measured at the rows. Each
runs the gate, the families, scaland and the load-recipe controls.

**S3.1 — one domain per carrier, found by its head (077 §5.1, §5.3).** The demand gate goes. Every
sort with a domain gets its `SortDomain` and `Fillable` rows; a block written on the carrier
replaces the derived row. A `SortDomain[T = B]` goal is resolved by `B`'s head: the one provision
at that carrier, never a search. A `SortDomain` provision not at its provider's own type is
refused (077 question 5). The witness rows move into a block on the carrier (je2mt, cxr5b,
hwd8a's `V`). `SortDomain[T = Colour].fill(?x)` at a concrete type outside a block now loads (S2
left it refused): a member goal through the dictionary built at load. First, measure what the
open gate moves (077 S1 measured its cost, not its rows). Rows: 077's row 2 answers 3 at
`Colour`. A domain written in a block answers one count on every path — a typed column, a
requirement, the rule member at a concrete type, an element of a derived domain, a tuple's
component. The witness is refused, by name.

**S3.2 — an unfilled slot is a type parameter (060.1 §9 item 3).** A written `?t` in a head's bound
is quantified: rigid in the body, fixed at each citation. A top-level unwritten slot is the
projection off its column: `?x: List` is `?x: List[T = x.T]`. `x.T` is writable in another
column of the head. A nested unwritten slot is a fresh rigid. First, measure what a rigid `?t` and
a rigid unwritten slot move. Rows: `pinT` and `pinL` refused, naming the slot; `rule same(?x:
List, ?y: List[T = x.T]) :- ?x <=> ?y` loads, and `same([1, 2], ?y)` answers `[1, 2]`.

**S3.3 — every citation of a typed column passes its `SortDomain` (060.1 §9 items 4 and 6; 077
§4).** A typed column requires `SortDomain[T = P]` for each type parameter `P` of the rule its type
names: a declared one, or a slot S3.2 made one. The citation passes it: built at load at a
concrete type (S3.1's lookup), the caller's own at the caller's parameter, an absence at an open
slot (§8.20, WI-857's marker). The clause builds the column's own dictionary from it at load,
through the carrier's provision. A ground column keeps the dictionary built in the clause
(WI-20261124-YFD7F S1). First, re-measure S1's run mode on this tree (`s1-probe.patch`; its
`resolve.rs` hooks placed again after AGR9S). Rows: the 36 marked rows pass the dictionary and
read no type off the value; one row for each source of a dictionary.

**S3.4 — a relation of facts is selected by type (060.1 §9 item 4; §8.16, §8.17; §8.13 decided
here).** A relation whose column types leave a slot open is parametrized. An entity's facts are at
their sort's parameters; a bare relation of facts is at its columns' open slots. The loader writes
each fact's type into its stored head, as a hidden argument the tree walks first. A fact with an
open slot is filed with a variable there (§8.17). A goal writes the type its citation fixes: a
constant at a concrete type; at a rule's type parameter, the type its `SortDomain` dictionary
names, read when the goal runs. A goal at a rule's parameter no `SortDomain` reaches is refused
at load, naming the guard (§9 item 6). A goal that fixes no type is refused at load (§8.13,
decided); the receiver bracket fixes it (`Holder[E = T].holder(h: ?w)`, decided). First, measure
the goals over facts that fix no type. Rows: `tag[T = Int64]` opens `wrap(1)` alone, where the
column's check opened both facts (the search's telemetry); §9 item 6's `some[T]` holds at `Int64`
and not at `String`; an open fact answers at every instance; `anyH` and the query `holder(h:
?x)` refused, naming the bracket.

**S3.5 — nothing read off a value (060.1 §9 S4, item 5; §8.23; §8.24 decided first).** A clause
takes its types from what its citation passed. Removed: the typed head's guard pins, its conform
pins and the `domain(?r, A)` pins (~280 rows); the simp guard's pin (6); a condition's (2); a
`domain` goal routed nothing (3). Refused at load: a citation that fixes a typed column at a
caller's parameter the caller holds no `SortDomain` for. The repair is a written `requires
SortDomain[T = …]` on the citing operation (§8.23 for a sort's parameter); 32 rows are rewritten so.
Rows: measurement 3 refused, and answering 1 with the requirement.

After S3: 077 S3b (the `check` member; measurement 4), S4 (the table deleted) and S5 (the text,
agreed first); 060.1 §9 S5 (the text).

## Taken by default (say if one should go otherwise)

1. **The slices in this order.** S3.2 comes before S3.3: the parameters a citation passes a
   `SortDomain` for include the slots S3.2 makes parameters. S3.4 comes after S3.3: a goal at a
   rule's parameter takes its type from the dictionary S3.3 passes.
2. **Lookup by head is `SortDomain`'s alone** (077 question 3). `Fillable` keeps the general
   search; derivation gives it one row per carrier.
3. **The type a dictionary names** is its provider's carrier type, each condition's parameter at
   the type its sub-dictionary names. A parameter no condition covers is a variable in the goal's
   key: `SortedSet`'s `O`, or the parameter of a carrier whose block has no condition. The
   selection is partial there, and the column's check keeps the rest out.
4. **The type step is a new key right after `Arity`**, walking the type as a term (§8.17 rules out
   one interned id). Leading positional arguments would move every reader of a head's
   positions. Only a parametrized relation's heads get the step; every other head is indexed as
   today.
5. **077's row 1** becomes: the witness is refused (question 5), and a domain written on its
   carrier answers one count on every path.
6. **A query is held as a rule-body goal** (§8.15): `holder(h: ?x)` at the prompt is decided by
   question 1 too.

## Decided (user, 2026-12-03)

1. **§8.13: refused at load.** A goal over a relation of facts that fixes no type is refused, naming
   what fixes it, as §9 item 2 refuses a rule's citation. A query too (§8.15).
2. **The spelling: the receiver bracket.** `Holder[E = T].holder(h: ?w)` fixes the type of a goal
   over an entity's facts, read as S2 reads a rule goal's receiver bracket. A bare relation of
   facts has no sort to name: an argument fixes it. 060.1 §9 item 6's example is written so.
3. **§8.24: `kb.resolve` types its goals** as a query is typed, and refuses one that leaves a type
   open.

## Questions for the user (as asked; decided above)

1. **§8.13 — a goal over a relation of facts that fixes no type** (deferred by the user to this
   stage, 2026-11-27). Over `fact holder(h: wrap(1))` and `fact holder(h: wrap(red))`: `anyH(?v)
   :- holder(h: ?x), ?x <=> wrap(v: ?v)`, or the query `holder(h: ?x)`. (a) Refused at load,
   naming what fixes the type, as §9 item 2 refuses a rule's citation. (b) Answered at every type:
   a variable at the tree's type step. S1 counted 3 test rows for (a) (wi1099 2, wi1096 1), with
   S2's `anyH` row, and no goal of the stdlib, the examples or anthill-todo. S1 read goals over
   open facts; S3.4 measures every such goal first.
2. **How a goal over facts names its type when no argument fixes it.** §9 item 6's own example,
   `rule some[T]() :- SortDomain[T = T], holder(h: ?w)`, writes nothing that ties `holder`'s `E`
   to `T`. (a) The receiver bracket, `Holder[E = T].holder(h: ?w)`, read as S2 reads `Box[T =
   …].twin(…)` at a rule goal; a bare relation of facts (`fact anyV(1)`) has no sort to name, and
   only an argument fixes it. (b) No new spelling: an argument fixes it, and the example is
   rewritten with a typed column, `rule some[T](?w: Wrap[T = T]) :- holder(h: ?w)`.
3. **§8.24 — a goal no load typed, at a typed rule** (open; needed before S3.5). 34 rows reach a
   typed rule through a goal no load typed, mostly a test's hand-built term handed to
   `kb.resolve`. Once nothing is read off a value, such a goal has no dictionary for its typed
   columns. (i) `kb.resolve` types its goals as a query is typed (`type_query_goals`, the CLI's
   path): one path for every goal, at a typing cost per raw call. (ii) `kb.resolve` stays untyped:
   such a goal fails loudly when it runs, and the 34 rows move to a helper that types the query
   first.

## S3.1 — built (2026-12-03)

Rows: `wi_v69ps_s3_domain_by_head_test`, unless named.

**What landed.**

1. **The demand gate is gone.** `sort_domain_derive::run` derives a sort's `SortDomain` and
   `Fillable` rows whatever the program asks
   (`wi_5g28a_sort_domain_test::every_sort_with_a_domain_gets_its_rows`). Measured first, with the
   gate open: no answer of the suite moved, and no family verdict. What moved were the 19 rows that
   list a sort's provisions exactly, and the gate's own row. They now leave the two specs out
   (`common::sort_provisions_outside_domain`), or count them (`wi869`: 14 rows to 18).
2. **A witness is refused** (077 question 5). A `provides SortDomain[T = X]` written by a sort that
   is not `X`'s carrier is a load error, `LoadError::SortDomainOffItsCarrier`, located at the
   clause. The check (`typing::sort_domain_off_its_carrier`) runs in `load_provides_clause`, before
   the clause files anything. MEASURED: checked after filing, a sort writing its parameter's domain
   gave three more errors. A tuple is skipped there, because `written_tuple_provisions` refuses it
   with its own reason. A `where` block on a witness adds no error of its own
   (`BlockRefusal::Witness`). The witness rows moved into a block on the carrier (je2mt b1, cxr5b,
   hwd8a's `V`).
3. **One domain per carrier, so no new lookup.** The plan said a `SortDomain[T = B]` goal is found
   by `B`'s head, never by a search. No new path was written. What holds instead: a carrier has one
   `SortDomain` provision. A witness is refused. A block on the carrier stops the derived row
   (`already`). The derived row is the only other. So the requirement machinery's search finds
   exactly one provision at a carrier. The resolver's structural read (`domain_evidence`) and a
   typed column read the domain table, which the block writes. Every path reads the same domain
   (row 1).
4. **A rule's guard is built where its goal fixes the type** (077's row 2). The clause typing reads
   a goal's bracket on every parameter its relation declares, a guarded one too
   (`relation::rule_goal_columns_at_goal`). Before, a guarded parameter was the routing's alone,
   and a citing clause's column stayed open: `List[T = ?A]`. The routing no longer refuses an
   argument that misfits the bracket. The clause typing refuses it, once (`wi_j9ssg`'s row: "type
   mismatch in cmp._1 (rule-column)"). On the way, a skip of the routing's refusals for a slot the
   bracket built was added. With the typing change it failed no row, so it was removed.
5. **A member goal at a concrete bracket reads a dictionary built at load**
   (`block_members::lower_concrete_member_goals`). `SortDomain[T = Hue].fill(?x)` becomes
   `apply_domain`, and `Pick[T = Letter].pick(?x)` becomes `apply_member`, as under a requirement.
   Refused, located at the goal: a bracket where no provision builds a dictionary, and `fill` under
   `Fillable`. The routing's bracket check skips a goal the lowering read, by a flag its caller
   passes (`refuse_unread_brackets`' `members_lowered`). MEASURED: a skip that read the goal's
   shape alone let such a goal load and answer nothing when the lowering was off.

**Rows.** Row 1: a domain written on its carrier answers one count on every path: a typed column, a
requirement, the member at a concrete bracket, a derived domain's element, a tuple's component, a
list's element. Row 2: `declaredSD[A = Colour](?w)` answers `[red]`, and at `Hue` the three hues,
through a typed query too. The member goals answer (`Hue` 3, `Letter` `b`, under `not` 2). The
five witness forms are refused, one error each. Two member goals are refused where nothing
provides one.

**Back-outs, measured at the rows** (2026-12-03):

| Back-out | What fails |
|---|---|
| [W] the witness refusal off (`typing::sort_domain_off_its_carrier` answers `None`) | The five witness forms. The plain one and the one with a block load clean. The other three are refused for what they break elsewhere, and no error names the witness: the dictionary's two layouts disagree (SHED7), and for the parameter's domain two resolutions are cyclic. je2mt b1 and S2's witness block load clean. |
| [G] the demand gate put back | 5g28a's first two programs list neither row. Row 2 is refused at `Hue`: "no impl provides `SortDomain`". Row 1 passes by design: its `countAt` states the requirement that opens the gate. |
| [T] the clause typing reads the bracket on unguarded parameters alone | Row 2 is refused: "a requirement of `SortDomain` the clause declares … the clause declares none". j9ssg's misfit loads clean. |
| [M] the lowering off | Row 1 and the member row load and answer nothing. The two refusals load clean. |
| [M+] the lowering off, and the routing's check reading those goals as S2 did | The same rows are refused: "a sort's type bracket … is not read". |
| [A] `sort_domain_derive`'s `already` answers nothing | S2's three conditional-block rows: a derived row stands beside the block's, and the block's goals are refused as unread. je2mt's carrier row passes either way: one row stands. |
| The routing's skip for a slot the bracket built (removed) | No row fails once [T] is in place. |

**Reviewed (/code-review high), three fixed.**

- A written query's goal whose argument misfits a guarded bracket loaded: the routing's check
  that item 4 removed was the only one a query met. It stands again for a query's goal alone
  (`goal_edge_citation`'s `query` flag); a clause's goal keeps the clause typing's one refusal.
  Row: `wi_j9ssg`'s `a_querys_bracket_refuses_an_argument_it_does_not_fit`.
- A block written on its carrier through an alias (`provides SortDomain[T = Hue]` in `Colour`,
  `sort Hue = Colour`) was taken for a witness's and dropped in silence, while its provision
  loaded. The block's check now reads the alias's head, as the provision's does. Row:
  `a_block_written_through_an_alias_of_its_carrier_is_its_domain`.
- An arrow-typed `SortDomain` was told to write its domain in the type's own sort. It has its
  own sentence now.

**Not in S3.1, found building it.**

- 077's row 2 as 077 wrote it, `?w <=> [?]` with no `fill`, loads and answers a conditional
  `[?_]`. The typed column's dictionary does not come from the citation yet. That is S3.3's. The
  row uses `SortDomain.fill(?x)`.
- A query's pattern takes no receiver bracket: query conversion refuses one. S3.4 opens it (the
  receiver bracket, decided).
- A goal built by hand and handed to `kb.resolve` is not typed (§8.24 (i), decided; S3.5's). A
  row that reads through `query_unary` does not see a column left open, so row 2 also counts
  through a typed query.

**Gate.** `scripts/test.sh`: 13 260 passed, 1 failed, 26 ignored. The one was atvc1's
spec-rule row, which pinned S2's refusal of the goal S3.1 opens. It now reads the S3.1 answer,
both colours, and its binary's 13 rows pass: 13 261 rows in all, S2c's 13 253 and 8 new.
`scripts/families.sh` green, no verdict moved. Controls, each compared with HEAD (56e9873fc) in a
worktree: two-step 1 (atvc1); fresh-load 7 and node carrier 30, each atvc1 and failures HEAD has
too. Fresh-load's 6: 2ksaa, 5cz9f ×4, 64272. Node carrier's 29: wi839 1, scpw9 15, zy2bq 13, all
"the bracket of … in a fact binds a type a stored term cannot hold". scaland `testFull` green
(871 tests, 2 skipped), its code unchanged.

## S3.2 — built (2026-12-03)

Rows: `wi_dapcn_s3_quantified_bounds_test`, unless named. Kernel-language text agreed with the
user and written 2026-12-04 (§5.3, "A bound's variables are the rule's parameters too"; three
sentences of §8.1).

**Measured first.** Every variable of a head's bounds made rigid in the body, over the whole gate:
27 rows moved, all in `wi_tests`. 17 were moved by a written `?t` and 10 by an unwritten slot.
By file: yfd7f 11, 5g28a 6, wi743 2, 0rrqp 2, and one each in 7b15v, bhcvt, S2's rows, kpbvx,
shed7 and wf14z. The standard library loaded unchanged, and no row of the examples, anthill-todo
or the CLI moved.

**What landed.**

1. **A bound's variables are quantified** (`typing::quantified_bound_vars`,
   `settle_head_bounds`). A variable a head's bound leaves to its citations is rigid in the
   body and fixed at each citation, as an operation's type parameter is. That is a written `?t`,
   a slot the bound leaves unwritten, a `?` written at a sort's parameter, and an alias's open
   `?`. A body that fixes one is refused at load, naming it: `rule pinL(?x: List) :- ?x <=> [1]`,
   "type mismatch in pinL.x.T (rule-type-parameter): expected x.T, got Int64". Before, it loaded
   and answered `[1]`.
2. **How a slot is named.** A written variable as written: `?t`. A top-level unwritten slot is
   the projection off its column: `?x: List` is `List[T = x.T]`, in both spellings of the
   column (`w: List` is `w.T`). A nested slot is named by the way to it through sorts'
   parameters: `?x: List[T = List]` is `List[T = List[T = x.T.T]]`. A head cannot write that
   name. It tells two nested slots apart: `expected y.T.T, got x.T.T`. Past a tuple's component
   the way is lost, and the slot is `?T`. An alias's `?` that occurs once is the slot it stands
   at (`sort Same = List[T = ?a]`, `?p: Same` is `p.T`). One that occurs twice is a tie, and
   stays the variable the alias names (`sort Two = Pair[A = ?a, B = ?a]`, `?a`). The loader
   mints the slot's variable in the bound sweep (`load::expand_unwritten_type_params_named`,
   `SlotNaming`; `MintedParam::RuleSlot`, `RuleOpen`), and the clause's typing names the rigid
   by its spelling (`MintedParam::RuleSpelled`).
3. **A projection off another column.** `x.T` may be written in another column's bound
   (`Loader::rule_head_projection`). `x` is a column: a variable of the head, or a name the
   head's own arguments are written under — the left side's, in a connective's head
   (`parse_head_column_names`). The bound sweep reads it as what `x`'s bound, expanded, writes at
   its sort's declared parameter `T` (`load::read_head_projections`), a chain in any order. It
   ties two columns as a written `?t` does: `rule same(?x: List, ?y: List[T = x.T]) :- ?x <=>
   ?y` loads, and `same([1, 2], ?y)` answers `[1, 2]`. Untied, `same(?x: List, ?y: List)` is
   refused: "expected y.T, got x.T". A projection that reads no type is refused where it is
   written: a column with no bound, a type with no such parameter — what a tuple or an arrow is
   built of is none (`x.fields`) —, a cycle (each projection of it).
4. **Left as they were.** A head column. A declared parameter: S2's, spelled as declared. A
   provider requirement's variables, its carrier and every variable of its instance, which its
   routing fixes (`Tagger[C = A, Out = ?e]`'s `?e`). An enclosing sort's parameter, rigid
   already. An equation's and a `===` law's head, which is no relation. A constraint's goals
   clause, which nothing cites: its variables' written types check what its goals find. A
   refused annotation's stand-in (`MintedParam::Refused`), so its refusal is the one report. A
   `?` at no sort's parameter — the column's whole type, a tuple's component — which writes no
   type, as an operation's `x: ?` writes none.
5. **S2's messages keep their spelling.** Only the body's rigids carry the spelled names. The
   clause's frame keeps the stored names, so the types a citation is handed read as before:
   "it is `List[T = ?T]`, and nothing fixes its `T`".

**The 27 moved rows, rewritten.** Each fixture whose body fixed a bound's variable now writes
the type, or lets the citation fix it:

- yfd7f (11, one fixture): `strs` declares its element and guards it, `rule strs[E](?l: List[T =
  E]) :- PartialEq[T = E], ints(?l)`; a guarded parameter is its requirement's, as before. [S]
  re-run on this spelling: the row fails as before.
- 5g28a (6): the nested row's value reaches `nest` through its citation (`nested_row(?r) :- ?r
  <=> [[a()]], nest(?r)`); axis B reddens this shape too (re-measured). The tie control `g(?a:
  List[T = ?A], ?b) :- one(?a, ?b)` is refused now, "expected ?A, got Int64": §9's S3 quantifies
  it as S2 did the introducer.
- wi743 (2): the bodies bind `[]` and `[[]]`, which fix no element; the queries type their
  variable, as a written query must (§8.15).
- 0rrqp (2): the bare `Box3` repair is refused now ("pr.x.T"), and the repair writes
  `Box3[T = Int64]`; `tag(?x: Wrap)` over a `Colour` body is refused ("tag.x.T").
- 7b15v (1): `IP[L = Bool, R = String]` writes the `R` its body fixes.
- kpbvx (1): `G` (`E = ?`) is refused, naming `p.E`; `H` takes the function.
- shed7 (1): `tie` and `tieU` have the body `true`; the citation `tie([1], [2])` fixes the tie.
- wf14z (1): `w1` and `w2` write `Result[T = Int64, E = Int64]`.
- bhcvt (1) and S2's (1): no rewrite. `a_value_is_no_type`'s refused annotation was reported a
  second time as a rigid; `a_laws_introducer_keeps_wi582s_refusal`'s law, whose introducer
  WI-582 refuses, likewise. The stand-in's and the law's exemptions (item 4) keep each to one
  report.

**Found by hand, fixed before the gate.** A whole-column `?` (`rule r(?x: ?) :- ?x <=> 1`) was
refused as "r.?" — an operation's `x: ?` loads, so it writes no type now. A tuple's component
`?` was read as a slot of the record's `type` field ("t1.?type"): a `?` is a slot at a sort's
declared type parameter alone (`type_param_syms_of`, not `domain_params_of`, which leaves
`Function`'s `E` out). Two nested slots printed alike, "expected ?T, got ?T (these render alike
… please report it)": the way names them. A projection written in a type the loader refuses and
replaces (`List[T = x.T].N`) crashed the loader on a debug assertion: it occurs nowhere in the
clause, and is dropped with the type, whose refusal is the one report. A projection read any
argument of the column's type term: `?y: List[T = x.fields]` over a tuple `x` loaded clean, the
tuple's field list read as a type; it reads a sort's declared parameter alone now. A field's
label in the head (`wrap(v: ?x)`'s `v`) was taken for a column, so `v.T` was refused as a
projection off a column with no type; it is an unresolved name now, as anywhere else.

**Reviewed (/code-review high), two fixed.**

- A constraint whose goals touch a typed variable's slot panicked the loader (`constraint c: no
  ?x: pl(?x: List), q(?x) -: true`): its goals clause has bounds, was quantified, and has no rule
  a message could name. Only a rule's clause is quantified now (`ClauseKind::Rule`). Row: the
  constraint holds at `[7]` and is violated where `q` finds `[1]`.
- In an equation's or a law's head, the parameter form's names were no columns: `rule eqP(x:
  List, y: List[T = x.T]) <=> 3 @[simp]` was refused, "unresolved type name 'x.T'", where the
  `?x` spelling loaded. The names are read off the connective's left side now. Row: both
  spellings load. Such an equation does not fire at an operation's call when a column is typed,
  even `?x: List[T = Int64]` written in full; S3.2 does not touch that, and the row measures the
  load alone.

**Rows.** A body that fixes a bound's variable is refused, one report each, in ten spellings: a
written `?t`, a top-level slot in both spellings of the column (WI-743's `sig_bare` and
`par_bare` with their old `[a()]` bodies), a nested slot, a slot past a tuple's component, an
anonymous `?` at the top and nested, an alias's open `?`, an alias's tie. Its control: the same
bodies under written types answer them, a whole-column `?` and a tuple component's `?` answer
what the body gives them, and two citations at `Int64` and `String` in one clause answer.
Untied columns are refused, at the top and nested ("expected y.T.T, got x.T.T", with no "render
alike"). A tie by a variable or a projection loads and answers `[1, 2]`, in both spellings of
the column; the tie holds at a query (`sameT([1], ["s"])` answers nothing, untied answers) and
at a rule goal (refused). A projection reads its column's element (`elem([7], ?e)` answers
`7`), a nested slot through it, and a chain in either order; a body that fixes the chain's end
is refused naming `x.T`. The six projection refusals, each located at the projection (a tuple's
`x.fields` among them), one in a refused type left to that type's report, and a field's label
that is no column. A guard's `?e` answers; a declared parameter is S2's, guard or none; an
equation and a law load, and an equation projects in both spellings; a constraint over a typed
variable is decided. An alias's tie holds at a query. S2's message keeps `List[T = ?T]`.

**Back-outs, measured at the rows** (2026-12-03; one build, a switch per mechanism, over the 22
files the mechanisms reach, 630 rows; the four found after that build, two by hand and two by
review, measured on the code before each fix). "The first three" are `a_body_that_fixes_…`,
`a_projection_ties_…` and `a_projection_reads_…`.

| Back-out | What fails |
|---|---|
| [R] the body's rigidity off: the variables flexible, as before S3.2 | The first three; 0rrqp's two rows, 5g28a's `an_unbounded_introducer_is_the_rules_type_parameter` and kpbvx's `a_rule_bound_typed_by_the_alias_is_the_pure_function`, whose refusals S3.2 moved there. |
| [N] the rigid named as stored, not as spelled | [R]'s seven, and wf14z's `a_typed_head_admits_a_value_whose_part_its_bound_fixes` (`e`, not `?e`). |
| [S] the bound sweep naming slots as before (`?T`) | The first three, 0rrqp's two (`?T`, not `x.T`; untied columns "render alike") and kpbvx's (`G`'s `?` takes no slot, and loads). |
| [W] a nested slot named without its way | `a_body_that_fixes_…` (`nested.?T`) and `a_projection_ties_…` (`sameN`'s two slots "render alike"). |
| [P] `x.T` not read as a projection | The three projection rows. |
| [C] the cycle check off | `a_projection_that_names_no_type_is_refused` (`e4` loads clean). |
| A projection read at any argument of the type term, not at a sort's declared parameter alone (found by hand) | The same row: `e7`, `x.fields` of a tuple, loads clean, the tuple's field list read as a type. |
| Every name an argument is written under, at any depth, a column (found by hand) | The same row: `e8`'s `v.T` is refused as a projection off a column `v`, where `v` is a field's label. |
| [D] a projection the frame does not hold asserted on | The loader panics on `e6`, as it did when found. |
| [F] the clause's frame named by the spellings | `a_citations_message_keeps_its_spelling`. |
| [O] a `?` in a head's bound minted as any variable | `a_body_that_fixes_…`'s control: `wholeQ` and `tupleQ` refused (`?_`). |
| [Q] a `?` at no sort's parameter quantified | The same control (`?`). |
| [K] every argument of a type term read as a sort's parameter | `a_body_that_fixes_…`: the slot past a tuple's component spelled `x.fields.head.type.T`. |
| [M] a sort's parameters read off its domain (`domain_params_of`) | kpbvx's row: `Function`'s defaulted `E` is left out, and `G` loads. |
| [A] an alias's `?` keeping the alias's name | `a_body_that_fixes_…` (`sm.?a`, not `sm.p.T`) and kpbvx's row (`E = ?_`). |
| [1] an alias's variable named as a `?` however often it occurs | `an_aliass_tie_is_kept` (`tw` holds a pair of two types) and `a_body_that_fixes_…` (`twFix.p.A`). |
| [G] a guard's variables quantified | `a_guard_…_left_as_they_were` (`outs.?e`). |
| [E] an equation's and a law's bounds quantified | `a_guard_…_left_as_they_were` (`eqG`, `lawP`) and S2's `a_laws_introducer_keeps_wi582s_refusal`. |
| [X] a refused annotation's stand-in quantified | bhcvt's `a_value_is_no_type` (a second report). |
| A constraint's goals clause quantified (review) | The loader panics on `a_guard_…_left_as_they_were`'s constraints. |
| A connective head's names read off the connective, not its left side (review) | The same row: `eqP` refused, "unresolved type name 'x.T'". |

**Gate.** `scripts/test.sh`: 13 268 passed, 0 failed, 26 ignored — S3.1's 13 261 and this
file's 7 rows. `scripts/families.sh` green, no verdict moved. Controls: two-step 0 failed;
fresh-load 6 and node carrier 29, the rows S3.1 recorded on its tree, for the same reasons
(fresh-load: 2ksaa, 5cz9f ×4, 64272; node carrier: wi839 1, scpw9 15, zy2bq 13, all "the bracket
of … in a fact binds a type a stored term cannot hold"). scaland `testFull` green (871 tests, 2
skipped), its code unchanged.

## S3.3 — built (2026-12-04)

> **Superseded in part** (WI-20261216-N0XG2, 2026-12-17): a citation whose argument is at every
> instance of a column's type variable no longer passes an absence — it is REFUSED AT LOAD,
> naming the variable and the repair: the bracket for a declared type parameter
> (`pairU[A = Int64]([])`), else a type for the argument — a variable the clause's head types, a
> `let` in an operation's body (kernel-language §5.3; an operation's call that fixes a parameter
> by nothing is refused where it owes a requirement there, §5.4, and the citation is held to the
> same). Items 3's third case, 4's "the absence" and 6 below describe what was built on
> 2026-12-04. The rows that pinned them assert the refusal now, renamed:
> `an_argument_at_every_instance_is_refused_at_load`,
> `a_value_at_every_instance_of_a_written_domain_is_refused_at_load` (was
> `a_fill_that_reads_an_absence_is_refused_naming_why`),
> `an_operations_citation_at_every_instance_is_refused_at_load` and
> `an_operations_citation_beside_a_routed_column_is_refused_for_the_open_one`; `n4`'s head writes
> its `E`, and `okRed`'s row is `an_operation_passes_its_own_dictionary_at_its_parameter`.

Rows: `wi_dapcn_s33_column_domain_test`, unless named.

**What landed.**

1. **One parameter read per type variable.** `install_typed_head_domain_goals` gives a clause one
   read for each type variable its typed columns' bounds name (`typing::domain_param_read`): a
   declared parameter, a slot S3.2 made one, an enclosing sort's parameter. It is
   `find_dictionary(SortDomain[T = ?#p], SortDomain, ?#p, out: ?#d, domain_param: true)`, stamped
   by the typed-head pass, so it runs as no goal. Every column that names the variable shares it.
   It is no guard's read (no `carrier_type`), so nothing refuses one left unrouted.
2. **The column's own dictionary is built at load** (`column_domain_dictionary`,
   `domain_dictionary_over`), laid out as a citation's at a concrete type is
   (`sort_domain_route`): the carrier's chain slots, a sub-dictionary per condition, a tuple's
   components under its labels, an alias's target. A variable's sub is its parameter read's `out`;
   a ground part's is built at load. It rides as `apply_domain`'s fourth operand,
   `apply_domain(?d, ?x, B, D)`. When the goal runs: the column's own routed `?d` first; else `D`,
   once every sub in it is bound; else the type read off the value, as before. That last is
   counted (`resolve::domain_value_reads_by_this_thread`), with the condition pin of a derived
   `fill`.
3. **What a rule-body goal passes** (`rule_goal_routes::domain_param_route`), at the type the goal
   puts the variable at (`guard_carrier_at_goal`). A construction puts it at what its fields
   write, where its type leaves another parameter open: `ok(value: 5)` puts `Result`'s `T` at
   `Int64`. S2's guards read the same type, so a guard there is built, where it was refused (see
   "Found building it"). A typed query's goal passes the same, less a caller's own:
   - at a concrete type, its dictionary built at load (`concrete_domain_or_type`). At a type with
     no domain to build (a function type, an abstract sort), the type itself, which the fill reads
     as its conformance check;
   - at a type variable of the caller, the caller's own: its parameter read there, else its
     written `SortDomain[T = X]` guard (`callers_own_domain`);
   - at a variable the goal's arguments are at every instance of, the absence
     (`every_instance_absence`, `UnavailableWhy::EveryInstance`; 060.1 §8.20). At each column
     the variable is in, the argument is a construction holding no variable whose TYPE leaves
     the variable open: `[]`, and `ok(value: "s")` for `Result`'s `E`
     (`fixed_at_every_instance`);
   - else nothing, and the fill reads the value.
4. **What an operation's citation passes** (`relation::domain_param_citation_route`), at the type
   the citation fixes the variable to: at the operation's own type parameter, what its `requires
   SortDomain[T = X]` gives (`sort_domain_route` over its frame); at a part the operation's typer
   could not infer, the absence. The typer writes such a part as its mark `TypeVar(name: ?_)`, which
   the route reads as the open variable it is (`open_literal_type_vars`). A ground part is built
   as the column's own read builds it. An operation's route is a dictionary eval builds, so a
   ground part with no domain passes nothing there. A citation whose routes are all empty is the
   goal the operation asks when it runs, routed as a query's (item 3).
5. **A `SortDomain` guard is the domain the column fills through** (`bound_states_a_requirement`).
   Before, any guard over a column's variable kept the column to its conformance check, which
   cannot generate. 077's row 2 as 077 wrote it, `rule declaredSD[A](?w: List[T = A]) :-
   SortDomain[T = A], ?w <=> [?]`, answers the three colours at `[A = Colour]`, where it answered
   one conditional `[?_]`. A column under any other guard keeps its check (S3.5's).
6. **An absence read is refused, naming why** (`resolve::dictionary_impl`; `marker_refusal`'s
   `EveryInstance` sentence): "the citation's argument is at every instance of this type parameter
   (`[]` is a list of every element type), so it holds no value of the type …". The search records
   the fault; the answer is undecided.

**Taken by default (say if one should go otherwise).**

1. At a concrete type with no domain to build, a goal passes the type itself: the fill's
   conformance check, as a dictionary built from the type at run time gives.
2. A column under a guard other than `SortDomain` keeps its conformance check. S3.5 decides it.
3. A caller that holds no `SortDomain` at its own variable passes nothing, and the fill reads the
   value. S3.5 refuses that (060.1 §8.23).
4. A compound type at a caller's variable (`List[T = E]` in `pickL[E]`) is not built from the
   caller's dictionaries: nothing is passed there yet.
5. S3.3 refuses nothing. Every case it does not route is left as it was.

**Found building it.**

- An operation's citation at `ok(value: "s")` failed when it ran: "expected requirement-chain
  Expr, got Discriminant(0)". The route for `E` was the typer's `TypeVar` mark, which the route
  read as a ground type with no domain, and passed the type itself where eval builds a dictionary.
  The mark is opened as a variable now, and an operation's ground part is routed as its column's
  own read is.
- The every-instance test read the argument's SHAPE. Found by the [B] back-out: with the
  citation's parameter routes off, `okAt[X]`'s goal `n4(ok(value: v))` was routed when it ran, as
  a query's, and `ok(value: red)` — a value with no variable in it — was read as at every
  instance of `T` too. The fill raised the absence for a value holding a `Colour`. The test reads
  the construction's type now, and a value spliced in at run time, which nothing at the goal
  types, is at no instance it can name.
- A `forall`'s body narrowed its condition. Found by the suite: S2's
  `a_constraint_guard_is_decided_as_its_clause_was_typed` loaded clean, where
  `forall ?x: tagV(?x) -: isInt(?x)` is violated by `wrap(red)`. The guard typed its condition and
  its body as one query (`KnowledgeBase::eval_forall_guard`), so `isInt`'s column put `?x` at
  `Wrap[T = Int64]`, `tagV` was passed `Int64`'s dictionary, and its column dropped `wrap(red)`.
  The condition is typed alone now: it selects the bindings (§6.2), and the body is asked of each.
  (The constraint's goals clause, `⊥ :- C, B`, holds the body as a conjunct; it is for the load's
  typing, and S2's check reads the body's column there, as before.)
- A goal the query does not commit to narrowed the goals around it. Found by the same reading:
  `KB.execute` of `tagV(?x), not(isInt(?x))` answered nothing, where `wrap(red)` is the answer.
  The query typer put a variable at a type a negand's column gives
  (`stamp_query_variable_types`), where a clause's typing does not: `bad(?x) :- tagV(?x), not
  isInt(?x)` leaves `tagV`'s `T` open, and the written query of the same goals is refused for it.
  The first fix read the negand alone. Read again before the review, it missed the two goals
  §5.3 names beside it: a branch of `|` and a quantifier's body. `forall ?x: tagV(?x),
  (isInt(?x) | true) -: isInt(?x)` loaded clean, and so did the same condition with `(forall ?y
  in []: isInt(?x))`; both are violated by `wrap(red)`. A column in a goal the query does not
  commit to types only that goal's own variables now (`Scopes`): a negand, each branch of `|`, a
  quantifier's binder and body, a discharge's binders, hypotheses and consequent. The row:
  `a_goal_the_query_does_not_commit_to_fixes_nothing_around_it`.
- A construction that leaves a parameter open put the variable at nothing. Found by the [B]
  back-out on `okFive`: with the citation's routes off, the goal `n4(ok(value: 5))` the operation
  asks when it runs read `Int64` off the value. The type a goal puts a variable at
  (`guard_carrier_at_goal`) was read through `goal_arg_type`, which takes a construction only
  where its type is whole, and `ok(value: 5)` is `Result[T = Int64, E = ?]`. So a rule-body goal
  and a query at such a construction passed nothing for `T`. And S2's guard there was refused at
  load: `eqAt(ok(value: 5))` over `rule eqAt[A](?r: Result[T = A, E = String]) :- PartialEq[T =
  A]`, "the goal puts it at a type nothing fixes", with the column's `E = String` written. A
  construction is at what its fields write now (`construction_type_at_goal`), as `[]` is at
  `List[T = ?]`, and `E` stays at the placeholder. Rows:
  `a_construction_that_leaves_a_parameter_open_fixes_the_ones_it_writes`,
  `a_requirement_at_a_parameter_a_construction_writes_is_built_there`.
- The first no-domain row measured nothing. Written to show an operation's ground part with no
  domain passing nothing, it cited `n4(ok(value: 5))`, and `Int64` has a domain: it read no value,
  and passed with [G] off. The row cites `Bag` now, whose domain is declined (its field names
  `List` bare), and fails under [G]: eval refuses the type, "expected requirement-chain Expr".
  `okFive` stays, as an operation's ground part that passes its dictionary.
- Not S3.3's, on HEAD too: an `Option` of a function value cited from an operation,
  `n8(some(value: f))` with `n8(?r: Option[T = ?t])`, flounders (`relation_floundered(…
  apply_domain(__domain_sub(Dictionary((), Term, impl: Option), 1), Closure))`).
- Not S3.3's, on HEAD too (measured at fc1086bc8): a column under a guard other than
  `SortDomain` answers a construction that leaves a parameter open conditionally.
  `eqAt[A = Int64](ok(value: 5))` answers `1`, not definite, with `E = String` written or `E = ?e`.
  The column keeps its conformance check, which waits on the `E` the value leaves open. A `List`
  column answers `[5]` definitely.

**Rows** (16). Short names in the table: the CONTROL, `a_fill_with_nothing_passed_reads_the_value`
(an uncited `pick` reads its element off the value, and is counted); the CONCRETE type,
`a_concrete_type_at_a_goal_passes_its_dictionary` (`viaColour` generates the three colours); the
CALLER'S OWN, `the_callers_own_dictionary_at_its_parameter` (a slot S3.2 made a parameter, and a
declared `[E]`, two goals down); ROW 2, `a_sort_domain_guard_is_the_domain_the_column_fills_through`;
the EVERY-INSTANCE row, `an_argument_at_every_instance_passes_an_absence` (`n2(ok(value: "s"))`); the
TYPE ITSELF, `a_concrete_type_with_no_domain_passes_the_type_itself` (`n4(ok(value: bag(items:
[1])))`, `?t` at `Bag`, whose domain is declined); the CONSTRUCTION, `a_construction_that_leaves_a_parameter_open_fixes_the_ones_it_writes` (a rule goal and
a typed query at `ok(value: 5)`); S2'S GUARD, `a_requirement_at_a_parameter_a_construction_writes_is_built_there`
(answers as its bracketed twin does); the ABSENCE'S REFUSAL,
`a_fill_that_reads_an_absence_is_refused_naming_why` (`box` of every `T`, the fault naming why);
`colours`, `an_operation_passes_the_sort_domain_it_holds`; `everyE`,
`an_operations_citation_at_every_instance_passes_an_absence`; `mixedN`,
`an_operations_citation_passes_an_absence_beside_a_routed_column`; `okRed`,
`an_operation_passes_its_own_dictionary_beside_an_absence`; `okFive`,
`an_operations_ground_part_passes_its_dictionary`; the NO-DOMAIN row,
`an_operations_ground_part_with_no_domain_passes_nothing` (`okBag`, one read, counted); the SCOPE
row, `a_goal_the_query_does_not_commit_to_fixes_nothing_around_it` (`KB.execute` of `tagV(?x),
not(isInt(?x))` answers `wrap(red)`; `forall ?x: C -: isInt(?x)` is violated with `C` each of
`tagV(?x)`, `tagV(?x), (isInt(?x) | true)` and `tagV(?x), (forall ?y in []: isInt(?x))`). Each
counts the reads a fill made off a value: none but the control's and the no-domain row's one.

**Back-outs, measured at the rows** (2026-12-04; one build, a switch per mechanism, over this
file's rows and S2's `wi_dapcn_s2_citation_fixes_types_test`, 63 rows; none backed out: 63
passed). The type-itself row came from the review, after the switches were taken out: it was
measured by an edit in place, the two rows marked so below, over 64 rows. The control and `colours` pass under every switch, by design: the control is the
instrument's, and `colours` is routed from the operation's `requires` as before S3.3
(WI-20260925-SHED7), the row being the guard that S3.3 left that source as it was.

| Back-out | What fails |
|---|---|
| [P] no parameter reads; the clause builds no dictionary | Nine: the concrete type, the construction, the caller's own, the every-instance row, the absence's refusal, `everyE`, `mixedN`, `okRed`, `okFive`. |
| [D] the run time ignores the built dictionary (`apply_domain`'s fourth operand) | [P]'s nine. |
| [R] a rule-body goal, and a query's, passes a parameter read nothing | The concrete type, the construction, the caller's own, the every-instance row, the absence's refusal. |
| [C] … nothing at a concrete type | The concrete type, the construction, the caller's own (the caller is passed nothing to pass on); the type itself (edit in place). |
| [Y] … nothing at a concrete type with no domain, where it passed the type itself (edit in place) | The type itself alone: the fill reads the value. |
| [O] … no caller's own | The caller's own. |
| [E] … no absence | The construction (its `?e`), the every-instance row, the absence's refusal. |
| [K] the type a goal puts a variable at read only off an argument whose type is whole (`goal_arg_type`) | The construction; S2's guard, refused at load as before. |
| [B] an operation's citation passes its parameter reads nothing | `mixedN`; the no-domain row, by its count. A citation that routes nothing is the goal the operation asks when it runs, routed as a query's: it passes `everyE`'s, `okRed`'s and `okFive`'s, and `Bag` itself. |
| [B] with [R] | [P]'s nine. |
| [V] … nothing at the operation's own parameter | `okRed`. |
| [T] the operation typer's `TypeVar` mark read as a ground type | `mixedN`, `okRed`, `okFive`; the no-domain row, by its count. |
| [G] an operation's ground part routed as a rule goal's: the type itself where no domain is built | The no-domain row: eval refuses the type, "expected requirement-chain Expr". |
| [7] a `SortDomain` guard keeps the column to its conformance check | Row 2. |
| [A] an absence read as a dictionary | The absence's refusal: the fault names no reason. |
| [N] a column in a goal the query does not commit to types the goals around it | The scope row: its negand, its branch and its inner body. |
| [W] a branch of `\|` and a quantifier's body read as goals the query commits to | The scope row: its branch and its inner body. |
| [F] a `forall`'s condition typed with its body | The scope row: each of its three `forall`s; S2's `a_constraint_guard_is_decided_as_its_clause_was_typed`. |

**Measured over `anthill-core`** (2026-12-04; S1's probe placed again at the clause opener, over
an optimized run of the crate, on this tree and on fc1086bc8 in a worktree; the crate green
under it). At each clause the resolver opens, a typed column whose bound holds a variable is
ROUTED when its dictionary is bound, or built whole from what the citation passed, and
UNROUTED when its fill will read the value. Its goal is MARKED when a load typed its citation,
BARE when nothing did. Tests, each counted once per kind:

| | fc1086bc8 | S3.3 |
|---|---|---|
| an unrouted column at a marked goal | 42 | 19 |
| an unrouted column at a bare goal | 46 | 21 |
| a routed column at a marked goal | 77 | 132 |
| a routed column at a bare goal | 0 | 3 |

So the plan's "36 marked rows pass the dictionary" is met in part: 24 of fc1086bc8's 42 pass it
now, 18 do not (kind 1 below); the 19th marked one is the no-domain row, new. A fill read a type off the value in 41 tests: 39 at a typed column, 2 pinning a
derived `fill`'s condition. Each of the 43 is one of these:

1. The caller holds no `SortDomain` at the variable, or the column is under another guard
   (060.1 §8.23; taken by default 2 and 3) — 18, all marked: 0rrqp 7 (a sort's operation cites
   its clause at the sort's `T` holding `O: WeakOrd[T]`), atvc1 3, 5g28a's demo2 2, d5wfq 2,
   j9ssg 2, cbrd2 1, z2p21 1.
2. An operation's ground part with no domain — 1: the no-domain row. Eval takes no type where it
   builds a dictionary, so nothing is passed. The type IS fixed: S3.5 passes something here, it
   does not refuse.
3. A goal no load typed: a goal handed to `kb.resolve` or `query_unary` (§8.24 (i), S3.5's) — 13:
   wi743, 0rrqp's `a_bound_at_the_callers_parameter_…`, 5g28a's `an_undetermined_element_type_…`,
   8rjk8, 9wvt7, bhcvt, kpbvx, qv5w5, wf14z, S3.2's `an_aliass_tie_is_kept`, shed7's
   `a_typed_head_interns_nothing_per_firing`, and two by design: cbrd2's
   `a_goal_built_at_run_time_is_passed_nothing` and this file's control.
4. A rule goal that puts the variable at a type neither concrete nor at every instance of it — 5:
   `Wrap.el([])` puts `T` at `List[T = ?]` and `Wrap.el(none())` at `Option[T = ?]` (shed7's
   `a_type_variable_bound_decides_every_value_it_is_handed`), a tuple (shed7's
   `a_type_with_no_domain_is_checked_not_refused`), a variable the caller holds no read of (S2's
   `a_goal_on_the_clauses_own_sort_stands_at_its_instance`, atvc1's
   `a_bracket_on_a_rule_body_goal_is_read`), and one by design (5g28a's
   `a_free_type_variable_with_no_caller_stays_undecided`). Taken by default 4 is the same kind.
5. A value at every instance reached through a variable — 1: S2's
   `a_value_at_every_instance_bound_to_a_variable_fixes_the_slot` (`?l <=> [], lst(?l)`); the
   goal reads `?l`'s type, which the test does not reach. `?x <=> ok(value: 5), n4(?x)`'s `E`
   is the same.
6. Nothing fixes the type, by design — 2: the scope row (`tagV`'s `?t`) and S2's
   `a_constraint_guard_is_decided_as_its_clause_was_typed`.
7. shed7's rows on the read itself, by design — 3: `a_typed_head_evidence_that_names_no_domain_is_a_fault`,
   and the two condition pins (`an_unwritten_argument_is_one_type_…`,
   `an_unwritten_type_argument_is_read_off_the_value`).

**Left for S3.5**, each a read S3.5 must route, not refuse, where the type is fixed: kind 2 (an
operation's ground part with no domain: pass the type as a rule goal does, or build the check);
kind 4's open compound (`List[T = ?]`: `List`'s dictionary over the absence, as an operation's
citation builds it) and its tuple; kind 5 (a variable bound to a value at every instance). Kinds
1 and 3 are §8.23's and §8.24 (i)'s, decided.

**Reviewed (/code-review high), three nits fixed.** Taken by default 1 had no row: a rule goal at
a concrete type with no domain passes the type itself, and backed out to passing nothing every
row passed. The type-itself row drives it (`viaBag` answers `1`, definite, no value read) and
fails with it backed out. A blank line left at the end of `resolve.rs` by the probe's removal;
a doc paragraph past the width. Checked and not a bug: a `forall` guard checked again at a later
load reads its condition's types afresh (`wrap(red)` added by a later load is a violation).

**Gate.** `scripts/test.sh`: 13 284 passed, 0 failed, 26 ignored — S3.2's 13 268 and this
file's 16 rows. `scripts/families.sh` green, no verdict moved. Controls: two-step 0 failed;
fresh-load 6 and node carrier 29, the rows S3.1 recorded, for the same reasons (fresh-load: 2ksaa,
5cz9f ×4, 64272; node carrier: wi839 1, scpw9 15, zy2bq 13). scaland `testFull` green (871 tests,
2 skipped), its code unchanged.

**Kernel-language text — agreed with the user and written 2026-12-04** (§5.3, after "A bound
that is a TYPE VARIABLE …"), as proposed below, with two sentences added, agreed with the user
too: at a concrete type with no domain the citation passes the type itself, and the fill only
checks that a value conforms; a construction fixes the variables its fields write. As
proposed: §5.3's paragraph "A bound that is a TYPE VARIABLE …" speaks of a bare `T` bound, and
reads the domain off the value where the citation passes none. After S3.3 every variable of a
typed column's bound has a domain parameter, and every citation passes it. Proposed, after
that paragraph:

> **Each variable of a typed column's bound is a domain parameter** (proposal 060.1 §9 items 4
> and 6). A typed column fills through the `SortDomain` of each type variable its bound names.
> That is a declared parameter, a slot the bound leaves to its citations, or the sort's own
> parameter. The clause takes one `SortDomain` dictionary per variable. It builds the column's
> dictionary from them at load, through the carrier's provision: `?x: List[T = x.T]` fills
> through `List`'s domain over `x.T`'s.
>
> Each citation passes the dictionary. If it fixes the variable at a concrete type, it passes
> that type's domain: `rule viaColour(?x: List[T = Colour]) :- pick(?x)` passes `Colour`'s, and
> `pick(?x: List) :- ?x <=> [?]` answers the three one-colour lists. If it fixes the variable at
> a type variable of the caller, it passes the caller's own. An operation passes what its
> `requires SortDomain[T = X]` holds.
>
> If the argument is at every instance of the variable, the citation passes an absence:
> `ok(value: "s")` is a `Result` of every `E`, and holds no value of `E`. A fill that reads an
> absence is refused, naming why.
>
> A `SortDomain[T = A]` guard is the domain the column fills through. So `rule declaredSD[A](?w:
> List[T = A]) :- SortDomain[T = A], ?w <=> [?]`, cited at `[A = Colour]`, answers the three
> one-colour lists.

The paragraph's "with `?x` bound the clause reads it off the value's type" stays: it is what a
citation that passes nothing still gets, until S3.5. The scope row's and the `forall`'s fixes need
no text: §5.3's "one in a `|` branch, under a negation or in a quantifier's body types its
variables for itself alone" (the `<=>` paragraph) and §6.2's guard already say what the code now
does.

## S3.4 — measured (2026-12-05)

The census the plan asks for first: every goal over a relation of facts, and what fixes its
type. Measured on eee2ed315 with a probe that changes no verdict (`s34-probe.patch` in the
session's scratchpad; not committed). Read: the full workspace (`scripts/test.sh`, every crate),
and the CLI over the five examples and this repository's anthill-todo store.

**How.** The probe reads each goal from the walk whose findings are reported: a rule body's
(`collect_rule_var_types`) and a written query's. The other walk of a rule, which reads its
columns, is left out. A bare relation's goal is read at its columns, as S2 reads it. An entity's
goal is read at its sort's parameters: the construction's type, walked once the clause is typed.
Each open variable is classed by what holds it:

- a concrete type, or a construction at every instance (`empty_fact(nil())`): **fixed**;
- a rule's parameter that a typed column names, a bound's `?t` or a declared `[T]`: **a parameter**;
- the slot of a head column that no bound types (`anyH(?v)`): **no parameter**, §8.13's;
- nothing at all: **free**, §8.13's.

**Numbers.** A site is one goal in one test's program. The library's goals are counted once.

| class | entity goals | bare-relation goals |
|---|---|---|
| fixed | 7 | 1 208: stdlib 2, examples 50, tests 1 156 |
| a parameter a typed column names | 82 | 1 |
| §8.13, no parameter (`anyH`'s shape) | 14 | 4 |
| §8.13, free | 1 | 7 |
| a parameter no field names (below) | 10 | — |
| an untyped whole column (below) | — | 219: examples 80, tests 139 |

Left out: an entity whose clauses include a rule (one goal, 0rrqp's `same`), and a constructor
with no clauses (one, wi907's `cons`).

**No goal of the stdlib, the examples or the anthill-todo store fixes no type.** Their goals over
facts are fixed, or at an untyped whole column. The second is github-todo's `description_view`:
4 goals in the example, and their copies in anthill-todo's bundled rules.

**§8.13 refuses 26 sites, in 17 tests of 10 files.** All are test programs.

- `anyH`'s shape, 18 (no parameter). dapcn S2 3: `anyH` itself (the row S3.4 flips), `tagP(?x,
  ?n: Int64) :- holder(h: ?x)` in `a_citation_is_refused_for_what_is_wrong_once`, and one program
  of `an_introducer_needs_no_guard`. 0rrqp 11, in 6 tests. 2nmxa 3, in one test. cr6gd 1.
- Free, 8. S1's three (wi1096 1, wi1099 2: `[]`'s element). cbrd2 2: `src(?x)`, and a
  constraint's guard read again. fdj0e 1 and jb6rs 2: a type written as data (`Box[V = ?]`,
  `Pair[L = ?, R = ?]`).

Each is rewritten with a bound (`?x: Wrap[T = ?t]`), a receiver bracket, or a typed argument.

w2jp7's `same(?f, ?g)` over `fact same(?f, ?f)` is counted with the untyped columns. The probe
classed it free. But its second column is a whole variable, and the open row `?Rho` comes from the
later `applyThunk(?g, ?r)`, not from the facts.

**A parameter a typed column names: 83 sites, all tests.** Each is `holder(h: ?x)` under a bound's
`?t` or a declared `[T]`, in S2's and 0rrqp's rows. S3.3 passes their `SortDomain`. None is at a
parameter that no `SortDomain` reaches. No goal stands under a `SortDomain` guard.

**Taken by default (say if one should go otherwise).**

7. **An untyped whole column is no open slot.** 219 sites: a column whose joined type is a bare
   variable that no clause types. The facts hold a type written as data (`holds(Shape)`,
   `held(Int64)`), a dotted name (`holdsNs(tbz.inner)`), or values whose types do not join
   (`description_view`'s second column, `some(?d)`'s `?d` beside `none()`). S2 skips such a
   column: no clause types it, and no check reads it. S3.4 does too. The relation is not
   parametrized there, and a goal selects nothing by type at it. Read as an open slot, all 219
   are refused, the example's four goals among them.
8. **A parameter no field names stays a parameter.** 10 sites: 8 programs of
   `wi_bvg8m_requirement_cite_test` (CLI), and 2 of fdj0e. bvg8m writes `sort Scope { sort T = ?
   … entity Cfg(scale: Int64)  fact Cfg(scale: 5)  rule r(?marker) :- Cfg(scale: ?s), … }`. The
   fact names no `T`, so it is open at `T`. The goal is in a clause of `Scope`, so it stands at the
   clause's own `T` (S2's rule; the probe classed it free). By the plan, that is a goal at the
   rule's parameter, and no `SortDomain` reaches it. So it is refused by §9 item 6, naming the
   guard. The 8 programs share one fixture: `Cfg` and its fact move out of `Scope`. A `requires
   SortDomain[T = T]` on `Scope` would change the law counts those tests assert.

**Not measured.**

- A goal handed to `kb.resolve` without a load: no typing reads it (§8.24 (i), S3.5's).
- Two tests, wi1000 and 2kv4y: the probe built a construction's type for a sort the loader had
  refused, and tripped WI-954's assertion. Their goals are not counted.
- An operation body's citations: 14 seen, none open. A whole-variable column there is skipped by
  S2's citation check and was not read.
- The probe prints a column as the goal walked it. So another goal can give a whole-variable
  column a structure there, as `applyThunk` does in w2jp7. The free class may hold more such
  columns; cbrd2's two are not settled.


## S3.4 — built (2026-12-05)

Rows: `wi_dapcn_s34_facts_by_type_test`, unless named.

**What landed.**

1. **A fact of a parametrized relation is filed by its type.** A relation of facts is
   parametrized where its columns leave a slot open. An entity's slots are its sort's parameters,
   less a named requirement slot. A bare relation's are the open variables of its joined columns,
   less a whole-variable column (default 7). Each fact is filed one step after its arity
   (`DiscrimKey::TypeStep`), under the key its own type gives, `__fact_type(s₁, …, sₖ)`
   (`typing::file_fact_type_keys`, `KnowledgeBase::file_fact_key`). A slot the fact leaves open
   is a variable in its key, so the fact answers at every instance (§8.17). A fact's own variable
   is open too: `dv(some(?d), ?d)` answers at `String` and at `Int64`. A retract takes a head out
   on the path it was filed on. The facts of an earlier load are filed again where a later load
   changes the relation's slots.
2. **A relation with a rule among its clauses is no relation of facts.** Its clauses are filed
   with no key, and a goal on it is matched against every head, as before.
3. **A goal writes the type its clause fixes** (`typing::settle_fact_goals`, once the clause's
   late positions are read). An entity's goal is at its sort's application; a bare relation's at
   its columns' open slots. Each slot is read in the clause's own terms:
   - a concrete type stays;
   - the clause's type parameter is its frame slot;
   - a slot the clause holds at every instance (§8.20) is the wildcard `__any_type`.

   The key is stamped on the goal (`NodeOccurrence::set_fact_key`). A written query's goal is read
   the same way. A drained query's goal writes no key, and selects nothing by type.
4. **The receiver bracket fixes an entity goal's type.** `Holder[E = Int64].holder(h: ?w)` is
   read in a rule body and in a typed query (`Loader::with_goal_receiver_bracket`). A pattern no
   typer reads (a structural browse, a goal built at run time) that writes one is refused. A
   call's receiver bracket types the call's arguments in the clause where it binds a closed type
   (`call_bracket_instances`): `FiniteCollection[C = List[T = Int64]].size(?x, ?n)` puts `?x` at
   `List[T = Int64]`.
5. **The routing carries the key** (`rule_goal_routes::route_fact_goals`, `route_query_goals`).
   The goal rides in its citation marker, with a `fact_type` entry. Each clause parameter in the
   key is the variable its `SortDomain` dictionary is read into: a typed column's parameter read
   (S3.3), or a written guard.
6. **The search selects by the key** (`resolve::within_fact_type`). A dictionary in it is the
   type the dictionary names (`sort_domain_dictionary_type`, default 3); a variable is the
   wildcard. `KnowledgeBase::query_view_keyed` matches the type step where the goal's key and the
   fact's unify, a wildcard on either side matching. The query cache is keyed by the type too.
   `ResolveStats::candidates_at_type` counts the clauses such a goal was matched against.
7. **Two refusals.** A goal that fixes no type is refused (§8.13, `TypeError::UnfixedFactGoal`), in
   a rule body and in a written query. It names the receiver bracket for an entity's goal, and the
   argument for a bare relation's. A goal at a clause parameter that no `SortDomain` reaches is
   refused, naming the guard (§9 item 6).
8. **A type written as data is a value of `Type`** (proposal 055 §2): in a fact's key
   (`written_value_type_term`), and in a relation's column (`clause_goal_columns`). `gbox(v: Box[V =
   Int64], n: 4)` is at `Gen[T = Type]`. The runtime's reading (`value_type_term`) is unchanged: a
   value it made with a sort at its head is a pair (`Instance(dictionary, value)`), no type.
9. **A relation's columns are read off the clause as written** (`body_without_goal_markers`, in
   `clause_goal_columns` and `relation_clause_columns`). The routing puts a goal in its marker
   after the clause is typed, and moves the goal's bracket onto the marker. Read off the routed
   body, `tagInt(?x) :- tag[T = Int64](?x)` met its goal without the bracket, at `Wrap[T = ?]`, and
   the query `tagInt(?r)` was refused.

**Taken by default, as built.**

- Default 7 holds as agreed: an untyped whole column is no open slot.
- Default 8 came out otherwise than the plan said. bvg8m's `Cfg(scale: ?s)` is not refused, and
  its fixture is not moved. The goal writes no field that names `T`, so §8.20 holds it at every
  instance of `T`: its key is the wildcard, and the clause's `T` is never read. Every `Cfg` fact
  is open at `T` too: no field names it, and a fact head has no bracket. All 11 CLI tests of
  `wi_bvg8m_requirement_cite_test` pass unchanged.

**Found building it.**

- A call's receiver bracket was not read by the clause's walk. `rule shown(?x, ?t) :- Show[T =
  List[T = Int64]].show(?x, ?t)` left `?x` a column nothing typed, and `shown(5, ?t)` loaded. Read
  now where the bracket binds a closed type. An entry naming a type parameter is left to the
  call's own typing: it is in its sort's terms, not the clause's. MEASURED, read in the walk: `rule
  direct(?x: T, ?r) :- Conv[A = T, B = Bool].conv(?x, ?r)` in a sort over `T` met the head's `T`
  with the sort's parameter itself, and was refused.
- A type written as data was typed as its own sort in a fact's head (`Box`), so its fact was filed
  where no goal met it. And a relation's column joined it as a construction: `fact holds(Box[V =
  Int64])` over `entity Box(v: Int64)` read its column at `Box[V = ?_]`, which tripped a debug
  assertion in fdj0e's and jb6rs's rows.
- A goal's bracket was lost to a relation's column reading once the goal was routed (item 9).
- The `Type` reading of item 8 was first in `value_type_term`, which every caller reads. A runtime
  `Instance(dictionary, value)` pair is headed by a sort too, and was typed `Type`: 5azsk's
  `a_parameter_a_pair_would_fix_is_refused_by_name` failed with "$.bin.v: expected Type, found
  Instance[Dictionary[impl = Car], car[n = 1]]". It is now read by the fact keys alone. A back-out
  of the scoped reading fails `gbox` alone, as A did.
- The walk's receiver bracket (item 4) adds a report to w6jh0's
  `a_contradictory_receiver_bracket_in_a_rule_body`. The call's own check reports the two
  arguments, as before. The walk now also reads `empty()`'s result, `Map[K = Bool, V = Bool]`,
  against the argument it fills: "type mismatch in empty.return (op-return)". It reads every nested
  call's result so: `size(put(put(Map.empty(), "a", 1), 2, 3))` reports `put.return` beside
  `put.key` (measured). The row counts three errors now.

**Back-outs** (measured at the rows, 2026-12-05; one build, a switch per mechanism, removed after).

Each row of the table is one switch in one build. Each fails the rows it names and no other row
of the selection: the S3.4 rows, and wi1096, wi1099, 0rrqp, 2nmxa, cbrd2, fdj0e, jb6rs, cr6gd and
the other dapcn files. The exception is [R] unscoped, under which nothing loads.

| | backed out | fails |
|---|---|---|
| F | no fact filed with a type | `tag`, `heldAt` at `String`, `intH`, the open facts' counts, and the §8.13 row's bracketed query (it met both facts) |
| K | the goal's type not passed to the search | the same rows |
| D | a `SortDomain` dictionary in a key read as the wildcard | `tag`'s count, `heldAt` at `String` (it holds), `bagColour`'s count |
| P | a fact's own variable filed as its type's placeholder, not open | `dv` |
| A | a type written as data typed as its own sort in a fact's key | `gbox` |
| J | a type written as data joined as a construction in a relation's column | fdj0e's `a_clause_headed_by_a_type_application_is_refused`, jb6rs's `a_constructors_bracket_binds_its_sorts_parameters` (the key's debug assertion) |
| 8 | no §8.13 refusal | `anyH` and the query load |
| 6 | no §9 item 6 refusal | the unguarded `bare` loads |
| B | a call's receiver bracket not read by the clause's walk | `sizes` refused, `sizesOf(5, ?n)` loads; cbrd2's `a_bracket_writing_every_parameter_is_the_typers` and `a_bracketed_call_reads_no_value` refused |
| R | a relation with a rule among its clauses read as one of facts | the stdlib does not load: `effect_map_entry` and `list_contains`, facts beside a recursive rule, have their goals refused by §8.13. Scoped to the rows' namespace: `prAny` refused |
| W | a relation's columns read off the routed body | the query `intH(?r)` refused, its column `Wrap[T = ?_]` |

What the table does not show:

- The bag rows' answers pass under D. The column's own check (S3.3) drops a value of another
  type, so only the count of clauses matched tells the selection.
- `tagInt`'s answers pass under W. The routed reading leaves its column untyped rather than open.
- Under 8, the two held rows below pass: the §8.13 refusal is all that fails them.
- Two rows load a program of their own (`sizes`, `prAny`). A back-out that refuses one would
  otherwise fail every row, as B and R first did.
- A marker that carried only the key once kept the goal's bracket too. No row drove it, and a
  probe found why: a relation of facts declares no type parameter, so a goal's own bracket on one
  is refused at load. It was taken out.

**Fixtures rewritten** (the census's 26 sites; each now writes what fixes the type):

- dapcn S2: `anyH`'s row is S3.4's now; `tagP`'s `?x` writes `Wrap[T = ?t]`. The guarded clause of
  the two-orders row writes `SortDomain[T = E]` beside its `PartialEq[T = E]`: a column under
  another guard reads no `SortDomain` of its own (S3.3, default 2), so the goal is refused by §9
  item 6 without it.
- 0rrqp: each `holder(h: ?x)` clause writes `?x: Wrap[T = ?t]`. The two rows whose subject was the
  inferred column (`u4`, `p1`) are dropped: that column is refused now.
- cr6gd: `r`'s `?x` writes `Int64`.
- wi1096: `empty_ints(?l: List[T = Int64]) :- empty_fact(?l)` carries the element type to
  `nil()`'s goal.
- wi1099: the rows read the relation by name. The query pattern `empty_stored(?x)` is refused now.
- cbrd2 (constraint typed): the guard's goal is built as a program builds one for `KB.add_guard`.
  Written as a query, it is refused where it is read.
- cbrd2 (bracket-built dictionary): unchanged. It loads again once the walk reads the receiver
  bracket.
- w6jh0: `a_contradictory_receiver_bracket_in_a_rule_body` counts three errors, not two, and
  asserts the third (above).

**Gate** (2026-12-05, after the review's fixes). `scripts/test.sh`: every crate passes except the
two rows held for the user below. wi_tests: 10 560 passed, 2 failed, 7 ignored. `scripts/families.sh`
is green, and no verdict moved.

**Held for the user** (both refused by §8.13 now; neither fixture is rewritten):

- `wi_cbrd2_no_typed_caller_test::a_composed_dictionary_answers_a_list_and_refuses_an_open_element`:
  `rule keep[A](?x: A, ?t) :- src(?x), …` over `fact src([1, 2])`, `fact src([])`.
- `wi_2nmxa_denoted_provision_binding_test::a_bounded_column_is_cited_with_an_argument_whose_type_holds_a_value`:
  `rule keep(?x: Cap.C, ?y) :- src(?x, ?y)` over `fact src(buf(v: 1), 10)`.

In both, the goal's argument is at a clause parameter that covers the whole column. The key's
slot is a part of that parameter's type (the list's element; `Buf`'s `N`), not the parameter, so
S3.4 cannot read it in the clause's terms. The citation does fix it, at run time.

**Known gaps.**

- (Fixed 2026-12-05, Q2 of the review.) A later load that changes a
  relation's slots files its facts again, but did not key the earlier goals again. MEASURED:
  over `fact kv([1], [])` and `fact kv([1], ["a"])`, `rule kvBoth(?b: List[T = String]) :- kv([1],
  ?b)` answered nothing once a later load added `fact kv([], ["b"])`, which opens the first
  column's `T`. One load of both answers `nil` and `["a"]`. An earlier clause no seal holds is
  typed again at every load, but not while its goals ride in their citation markers, and the
  routing's `has_stale_marker` reads only the requirement slots. Now `file_fact_type_keys` names
  the relations an earlier load's fact was filed again for, and
  `retype_readers_of_refiled_relations` takes the markers off each earlier clause with a goal on
  one. The sweep types it again: `kvBoth` answers `nil` and `["a"]`, and `rule kvSecond(?b:
  List[T = String]) :- kv(?a, ?b)`, which the new slot leaves open, is refused at the later load
  with the error one load of both gives (§8.13). Rows: s34's
  `a_later_load_that_opens_a_slot_types_an_earlier_goal_again` and
  `a_later_load_that_leaves_an_earlier_goal_open_is_refused_as_one_load_is`, both failing with
  the markers left on, and no other row of `wi_tests` (measured over 10 583 rows).
  A clause its own load elaborated is not typed again: a body its requirements were woven into
  (the weave replaced it, and no copy of the written body is kept), or one holding a value paired
  with its dictionary. MEASURED: `rule kwAt[E](?b: List[T = E]) :- SortDomain[T = E], kw([1],
  ?b)` answered nothing at `String` after the same later load, where one load answers `nil` and
  `["a"]`; so did `rule kpBoth(?b: List[T = String]) :- kp([1], ?b), firstOf(["z"]) <=> some(?)`,
  its `["z"]` paired with `List`'s `Stream` dictionary. Such a later load is refused now (user,
  2026-12-05: "Yes, refuse it"; `LoadError::ChangesEarlierFactSelection`, built by
  `refuse_elaborated_reader`), at its first clause that changes how the relation's columns read,
  naming the earlier clause, in the author's words (agreed with the user 2026-12-05): "A fact for
  's34.woven.kw' changes the types its facts are looked up by. 's34.woven.kwAt' was loaded
  earlier and looks them up by the old types. Its body was built with its providers at that
  load, and is not checked again. Load them in one call". Where the later load leaves the relation with no open slot, or adds
  a rule to it (`Refiled::by_type`), every clause of it is filed with no key, and a goal is
  matched against every head whatever key it holds, as in one load: the load stands. The refused
  load does not unwind: its facts stay filed under the new slots, and the clause still selects by
  the old key (MEASURED: `kwString` answers nothing after it). So the refusal is recorded on the
  knowledge base (`KnowledgeBase::stale_fact_selections`) and raised again by every later load,
  until a layer's discard takes it back, as `EqualityOfEarlierSort` is (found by review). A
  reader that is itself a refused load's clause is not refused over: that load reported it.
  Stricter than one load at a goal under `not`, `|` or a quantifier of such a clause,
  which selects at every type in either: the refusal does not tell such a goal apart. Rows: s34's
  `a_later_load_that_files_again_the_facts_a_woven_clause_selects_is_refused`,
  `a_later_load_that_files_again_the_facts_a_paired_clause_selects_is_refused` and
  `a_later_load_that_makes_a_relation_one_of_no_type_loads_over_a_woven_clause`; back-outs [V1]
  to [V3] in its ledger. 060.1 §9 item 4 has the rule.
- A negated goal, a branch's and a quantifier's write no key, and are matched at every type.
  §8.13 does not hold them. A branch answers at the wrong type, measured: `orStr(?w) :- Holder[E =
  Colour].holder(h: ?w) | ?w <=> wrap(v: green)` answers `wrap(v: 1)`, beside `wrap(v: red)` and
  `wrap(v: green)`. A branch's bracket is still checked against its arguments. A negand with a
  ground argument is held by that check: `not Holder[E = Int64].holder(h: wrap(1))` fails, as it
  should. With an open argument it flounders, on any relation: `not plainP(n: ?w)` over `fact
  plainP(n: 1)` gives a residual answer too.
- A receiver bracket entry that names a type parameter is not read by the clause's walk. A goal
  over facts fixed only by one is refused (§8.13).
- The rules of an entity relation are filed with no key; a goal reads them at every type.
- A tuple dictionary (no `SortDomain` entry) gives the wildcard.
- A non-linear stored key (`__fact_type(?a, ?a)`) is over-approximated: the key match binds
  nothing.
- `sealed.rs` stamps nothing for `fact_type`.
- A rule-body bracket that does not fit is reported twice (entity field, rule column).
- (Fixed at review.) The §9 item 6 refusal suggested "type a head column with `E`" even where one
  was typed with it. It names the guard alone now. A query's §8.13 refusal named "a typed column
  of the rule's head", which a query has none of. The list is now its arguments, its receiver
  bracket and another goal of the clause, as S2's is.

## S3.4 — a rule held to what an operation is held to (measured 2026-12-05)

**Direction (user, 2026-12-05), on the two held rows:** "We should have the same decisions for
rules as for operators", and "If sh1 works, then same rule also should work". `sh1` is
`operation sh1[A](x: A) -> Int64 requires Show[T = A] = Show.show(x)` over the held cbrd2 program.

**Measured, a rule beside its operation** (debug CLI; each a probe):

| case | operation | rule |
|---|---|---|
| `sh1`, `rule sh1[A](?x: A, ?t) :- Show[A], Show.show(?x, ?t)` | `5` → 1, `[1, 2]` → 11, `[]` refused | the same |
| a body that fixes a guarded `A`: `sh5 … requires Show[T = A] = lenL(x)`, `rule pinG2[A](?x: A) :- Show[A], ints(?x)` | refused | loaded |
| a guard at a composite, `Show[T = List[T = E]]` | 11 | refused, "unresolved name 'E'" |
| a goal at a larger instance, 060.1 §1's `sameL[A](?x: A) :- Eq[T = A], same(cons(?x, nil()), cons(?x, nil()))` | — | refused, "a type nothing fixes"; so before this change |

The composite guard: the loader reads a rule guard as a requirement only where one of its
bindings is a bare introducer (`try_body_tvar_guard`), and a rule requirement's carrier is one
variable, read in ten typer files. The larger instance: `declared_route` answers only a goal at
one of the caller's parameters, and a call at a composite composes (`composed_from_guards`) where
a goal does not. Neither is built here.

**Built.** A guarded type parameter the clause declares is
rigid in the body (`settle_head_bounds`), and a guard's variables are quantified
(`quantified_bound_vars`): its carrier, and a type its spec's members are at (`?e` of `Tagger[C =
A, Out = ?e]`). An equation's and a `===` law's introducer is not: it needs its guard, and it is
matched at a redex (`is_cited_relation_clause`; wi1090's and 8j8ng's laws failed without it).
`pinG2` is refused, "expected A, got Int64". `k8[E](?x: List[T = E]) :- src(?x), SortDomain[T =
E]` loads, and `k8[E = Int64](?x)` answers `[1, 2]` and `nil`: refused by §8.13 before, the
guarded `E`'s variable bound by the body and the key reading it in no term of the clause. The held
`keep`, written as its operation would be, loads: `keep[E](?x: List[T = E], ?t) :- SortDomain[T =
E], src(?x), Show[T = E], Show.show(?x, ?t)` answers 11 at `[1, 2]` and 11, 100 at `[E = Int64]`,
and `keep([])` is refused, naming `SortDomain` at `keep`'s `E`.

**What it moves** (`ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core`, then the failing
families again after the law fix): 43 rows of `wi_tests` fail, in 20 files. Two are the rows held
above; 41 are new. Nearly all are WI-582's idiom, a guarded rule whose body finds its value —
`rule g[A](?a: A) :- src(?a), Summable[A]` — and the citations that leave `A` to that body —
`answer(?r) :- anchored(?x, ?r)` over `anchored[A](?x: A, ?r) :- require d: Desc[T = A], seed(?x),
d.tag(?r)`. qmfc5 12, yfd7f 11 (one shared rule, `strs[E](?l: List[T = E]) :- PartialEq[T = E],
ints(?l)`), j9ssg 2, c6gk8 2; one each in pw9a0, mhrn1, the dapcn s3 file (`outs`, its `?e` and
its `A`), the dapcn s2 file (`toS`, its `U`), cbrd2, atvc1, 8dxvk, 7b15v, 53w12, 3tfwv, 2nmxa,
2ksaa, wi743, wi742, wi642 and wi1040. 2ksaa's and 2nmxa's column is a spec's member (`?x:
Cap.C`), whose carrier the guard names. The rest of `anthill-core` passed; the other crates were
not run.

**Text that changes with it** (kernel-language §5.3 and §8.1; 060.1's S2 and S3 rows and its
status): §5.3's "A guard's variables are not quantified: its requirement fixes them", and §8.1's
"A rule-bracket introducer with a guard … is a different construct and keeps its own reading".
Written 2026-12-05, after the decision below.

**Decided (user, 2026-12-05): "Yes, full parity".** What is built is the paragraph above, and
two holes it led to, closed here.

**A guard under a name escaped it.** `rule n1[A](?x: A, ?r) :- require d: Desc[T = A], seed(?x),
d.tag(?r)` loaded with its body fixing `A`, where `require Desc[T = A]` and `Desc.tag(?r)` was
refused. The loader builds `d.tag(?r)` as the woven call it means (`Expr::ApplyWithin`, 060.1
§8.6), and the rule-body sweep skipped every body holding one, as typed by the run that wove it
(WI-20260925-P7VP4). So such a clause was never typed: not held rigid, and not checked for a
contradiction, a dot or a stamp either. The sweep now asks whether a weave ran on the clause
(`rules.rs`'s `body_was_woven`). Only a clause with a written requirement has a call the loader
wove, and the weave of its requirements prepends a read to every such clause, so that read says it
was woven. 17 more rows moved: qmfc5's named rows, 8dxvk's provider row, mhrn1's `named`, wi1040's
`via`, j9ssg's two.

**A guard is a supplier.** With `A` rigid, `rule linked[A](?x: A, ?y: A) :- Relatable[T = A],
related(?x, ?y)` was refused where nothing provides `Relatable`, "a call … whose instance … this
clause leaves open, and nothing provides `Relatable`" (WI-20261013-RYDNV), while `operation
linkedOp[A](x: A, y: A) -> Bool requires Relatable[T = A] = related(x, y)` loads. The check's doc
named the clause's `require[…]` among the suppliers; the guard that replaced it (060.1 §5) was
never read there. It is now (`call_class.rs`'s `dispatch_to_the_clause`). The 2026-12-02 build
refuses it too: wi642's row met it once its body stopped fixing `A` at `Blob`.

**The rows, rewritten.** Each keeps its subject. The body stops finding the value, and the
citation passes it: `anchored(leaf(), ?r)` over `anchored[A](?x: A, ?r) :- require d: Desc[T = A],
d.tag(?r)`, `cmpS[A = Int64, WeakOrd = Descending](1, 5)`, `keep[A = List[T = Int64]]([], ?t)`.
Where a goal of the body was the subject, it reads the column without fixing it (`@b <=>
@a.length()`, `not(cmp(?a, ?b, 4) & cmp(?b, ?a, -4))`). Where the refusal is the new rule, the row
asserts it: wi1040's acceptance (d) is closed by refusal, dapcn s2's `toS` and s3's `outs` are
refused, 3tfwv's `lateG` too.

**Gaps found on the way, older than S3.4** (each measured on the 2026-12-02 release build; none
built here):

1. A guard at a composite type, `Show[T = List[T = E]]`: refused, "unresolved name 'E'" (above).
2. A goal at a larger instance, 060.1 §1's `sameL`: refused, "a type nothing fixes" (above).
3. A construction written as a goal's argument is not checked against the callee's column, as a
   variable is (`TypeErrorContext::RuleColumn`): `rule c() :- a4(other())` over `rule a4(?x: Leaf) :- true` loads and answers
   nothing, while `rule c(?y) :- a4(?y), ?y <=> other()` is refused. qmfc5's
   `two_variables_bounded_by_the_spec_are_still_two_dictionaries` pins it.
4. A goal's dictionary at a spec that receives on no parameter is not built at load. `mine(pb(k:
   1))` over `rule mine(?x: Pairing.B) :- true` is refused, "`Pairing[B = PB]` is not decided by
   the goal's types" — also where an alias writes `A`, the instance then ground — and so is `rq(pb(k:
   1))` over `rule rq[X](?x: X) :- Pairing[B = X]`; `operation opq[X](x: X) -> Int64 requires
   Pairing[B = X]` called at `pb(k: 1)` loads. And the member spelling with a bracket,
   `Pairing[A = Int64].B`, drops its `A`. 2ksaa's row pins the refusal.
5. A citation does not fix a guard's variable in the caller's types: over `outs2[A](?x: A, ?o:
   List[T = ?e]) :- Tagger[C = A, Out = ?e], ?o <=> []`, `rule c2(?o) :- outs2(it(n: 1), ?o)` leaves
   `c2`'s column `List[T = ?e]` open, and its query is refused; the query `outs2(it(n: 1), ?o)`
   answers `nil`.

Filed as WI-20261205-SQ17T, one ticket for the five (the user, 2026-12-05), behind this ticket.
Each was measured again on the working tree and on the 2026-12-02 release build: the same verdict
on both. Each has its operation twin beside it (1, 2, 4), which loads.

**Back-outs** (2026-12-05; all of `wi_tests` at opt-level 2, one switch at a time, removed after).
Each fails the rows named, and no other row:

| switch | what it backs out | fails |
|---|---|---|
| G1 | a guarded type parameter rigid in the body | wi1040 (d), 3tfwv's unbound-argument row, dapcn s2's element row, yfd7f's evidence row, s34's two parity rows |
| G2 | a guard's variables quantified | dapcn s3's `a_guards_variables_are_quantified_…` |
| N | a clause with a written requirement typed until its weave's read marks it | s34's `a_guarded_parameter_is_rigid_…` (`pinN` loads) |
| S | a guard counted as a supplier of its spec | wi642's `declared_in_body_requires_loads_clean` |
| L | (forward, before the decision below) an equation's and a `===` head's introducer held rigid too | wi1090's introducer row, 8j8ng's law row |
| E | (after it) an equation's and a `===` head's parameter flexible in its condition again | wi1090's introducer row (its pinned `===` head loads), 8j8ng's `a_laws_parameter_its_condition_fixes_is_refused` |
| M | a clause with a written requirement never taken for woven at a later load | s34's `a_guarded_clause_is_not_typed_again_at_a_later_load`, and 13 rows of 10 other files that load again over a woven clause |
| B | (after the second decision) an equation's and a `===` head's bound variables flexible in its condition again | 8j8ng's `a_laws_bound_variable_its_condition_fixes_is_refused`, wi1090's `a_struct_eq_heads_bound_variable_its_condition_fixes_is_refused`, dapcn s3's `a_guards_and_an_equations_bound_variables_are_quantified` |
| Lf | (after it) every variable of an equation's head read as the caller's, a right side's too | 8j8ng's `a_variable_only_on_a_laws_right_side_is_its_conditions` ("pick.?t") |
| I | (after it) an introducer WI-582 refused on a `===` law quantified: its variable not marked | dapcn s2's `a_laws_introducer_keeps_wi582s_refusal` (a third report, "h.?U") |
| D | (after the third decision) the resolver's rewrite declining on a bound whose variable the match left unfilled | 8j8ng's right-side row, wi_8rjk8's `a_bound_the_guard_fills_waits_for_the_guard` and `the_bound_that_waited_rewrites_an_occurrence_goal` |
| R | (after it) that bound not read again on the guard's witness | the two wi_8rjk8 rows (`pick(2)` fires to `wrap("a")`) |
| T | (after it) the typer at load delaying that bound too | the two wi_8rjk8 rows: the load applies the equation to `drive`'s call, and rewrites the rule body's `pick(2)` to `wrap("a")`, refused ("expected Int64, got String") |
| W | (after the review below) an equation's written right side keeping `?x: T` as its mark | wi_8rjk8's `the_bound_that_waited_rewrites_an_occurrence_goal` (`wrap(v: typed_var(42))`) and `a_typed_variable_on_both_sides_is_its_variable_in_the_rewrite` (its load refused) |

The other rewritten rows pass under every switch, by design: they leave the parameter to the
citation. The rows' sites say the same. The first full run under G2 died of a SIGSEGV after 8 s; two
full reruns and a run split in eight groups did not reproduce it (each 10 563 passed, 1 failed: the
dapcn s3 row). It is recorded here, not explained. B, Lf, I, D, R and T were measured again
together, over all of `wi_tests` (10 577 rows; none fails with no switch). D, R, T and W were
measured again after the review's fix, over all of `wi_tests` (10 579 rows; none fails with no
switch).

**Decided (user, 2026-12-05): "ok, make it rigid".** An equation's type parameter is rigid in its
condition too, and a `===` head's, as a rule's and an operation's are. The exception built first
(`is_cited_relation_clause` deciding it) let a condition narrow the parameter in silence: 8j8ng's
`rule mul_div: div[A](mul(?a, ?b: A), ?b) = ?a :- …, nz(?b)` over `rule nz(?b) :- neq(?b, 0)` loaded
with `A` solved to `Int64`, and held at `Int64` alone though it is written `[A]`. Now:

- `settle_head_bounds` holds every declared parameter of a rule's clause rigid, guarded or not. A
  constraint's goals clause keeps its guarded parameters flexible: nothing cites it, and its goals
  find its values. Quantifying a bound's variables (060.1 §9 item 3) is unchanged: an equation's
  bound is not quantified. (Changed by the second decision below.)
- The refusal names an equation by its subject, the operation its left side applies: "type
  mismatch in div.A (rule-type-parameter): expected A, got Int64" — it said `eq.A`, the
  connective (`parameter_owner`, at the four sites that report a parameter the body fixes).
- 8j8ng's plain-`nz` rows write the law at `Int64` (`LAW_INT`), and a new row asserts the `[A]` law
  over it is refused. wi1090's `p1090` is of every type (`?x === ?x`), and the row asserts that
  `p1090` at `Int64` refuses the `===` head, "type mismatch in g1090.t".
- Kernel-language §5.3: the sentence that excepted equations replaced by the rule and its example
  (`mul_div` refused; written at `Int64`, it loads). 060.1's S3.4 amendment says the same.

The review's first finding (`body_was_woven`'s later-load branch driven by no row) was wrong: with
the mark backed out ([M]) 13 rows of other files fail at their later load ("expected surface
expression", "expected A, got ?"). The new s34 row pins the named guard's case beside them.

**Decided (user, 2026-12-05): an equation's bound variables too.** The review of the change above
found that a variable written in an equation's bound stayed flexible in its condition, while a
declared `[A]` was rigid. So `div(mul(?a, ?b: ?t), ?b) = ?a :- EuclideanDomain[T = ?t], nz(?b)`
loaded and held at `Int64` alone, and the `[A]` spelling was refused. The user: "if it is variable,
which hold type of value from caller, than yes, it should be the same as type-parameter". Now:

- `quantified_bound_vars` reads every rule clause, an equation's and a `===` head's too.
  `is_cited_relation_clause`, which excepted them, is removed. A bound's variables are quantified
  where the variable the bound types holds a value the caller passes. The caller passes an
  equation's left side, the call it rewrites, and both sides of a `===` or `!==` head, the goal it
  answers. A variable only on an equation's right side is its condition's: its bound's variables
  are not quantified, and the condition may fix them.
- `mul_div` at `?t` is refused: "type mismatch in div.?t (rule-type-parameter): expected ?t, got
  Int64". So are `append(?l: List[T = ?e], []) = ?l :- nzl(?l)` ("append.?e") and
  `g1090(?x: ?t) === ?x` over `p1090` at `Int64` ("g1090.?t"). Written at `Int64`, each loads.
- A bound that does not fit names the subject too: "type mismatch in div.b (rule-bound)", where it
  said `eq.b` (the review's second finding). `parameter_owner` is renamed `reported_owner`, and
  both refusals of head types read it. A refusal in a condition still names the connective
  (`eq.body`): 24 sites in six files report through `ClauseSite::name`, left as they were.
- Kernel-language §5.3 and 060.1's S3.4 amendment say the same.

The library has one equation with a typed variable and a condition, `field.anthill`'s
`mul[A](recip(?a: A), ?a) = ?o :- …`, declared at `[A]`: no stdlib verdict moves. A guard written
at a bound variable declares no requirement, as a rule's does not (§8.7: a type parameter on the
introducer, and a guard at it). So `div(mul(?a, ?b: ?t), ?b) = ?a :- EuclideanDomain[T = ?t],
nzg(?b)`, over `nzg[A](?b: A) :- EuclideanDomain[T = A], …`, is refused at `nzg`'s goal, with the
change and without it, as its rule twin is. Written `[A]`, both load.

**Found: an equation with a typed variable only on its right side never fires.** `rule pickIt:
pick(?x) <=> w(?y: ?t) :- src(?y) @[simp]` loads, and nothing applies it, with the change and
without it (MEASURED 2026-12-05). The resolver's rewrite checks each typed variable's bound before
the guard runs (`typed_pattern_bounds_hold`). It declines on a variable the left side's match left
unbound, so `kb.simplify(pick(3))` answers `pick(3)`. The load does not apply it in an operation
body: "`pick` has no body, and no `@[simp]` equation of it rewrote this call". §5.3's "What the
guard BINDS is part of the answer" carries a guard's witness into the rewrite, and said nothing of
a bound on it.

**Decided (user, 2026-12-05): "Y is unfilled - delay", and at load "refuse".** The resolver's
rewrite reads such a bound after the guard. `typed_pattern_bounds_hold` sets aside a bound whose
variable the match left unfilled, and a requirement at it (`UnfilledBound::Delay`).
`fire_simp_equation` then reads the bounds again on what the guard bound
(`UnfilledBound::Decline`). A variable the guard left unfilled is undecided, and the equation does
not fire. The typer at load declines as before (`simp_rewrite::try_fire`), so an operation body's
call that only such an equation would rewrite is refused. Rows: 8j8ng's right-side row drives
`pick(3)` to `w(5)`. wi_8rjk8's `a_bound_the_guard_fills_waits_for_the_guard` drives `pick(1)` to
`wrap(42)`, leaves `pick(2)` standing (its witness `"a"` is no `Int64`), and asserts the load's
refusal. Kernel-language §5.3 has a paragraph beside "What the guard BINDS", and a sentence in the
load paragraph.

The user stated the rule behind both decisions the same day: "flexible or rigid variable depends
from where it come - inside or outside rule. If outside - we can't know it in rule, its rigid. If
inside - flexible (we control it). As with type parameters in operations". §5.3's paragraph opens
with it.

**Gate (2026-12-05, after the bound-variable decision): three rows failed**, alike on the shared
base and under two steps; families green. Each held the old rule:

- dapcn s3's `…_an_equation_is_left_as_it_was`: `lawP` and `eqG`, whose conditions fix `?t`, are
  refused now. The row asserts both refusals, and is renamed
  `a_guards_and_an_equations_bound_variables_are_quantified`.
- wi903's `typed_bound_on_a_guarded_equation_follows_the_tag`: `pick(?x: Summable.T, ?y) = ?y :-
  gt(?y, 0)` over `operation pick(x: Int64, …)` is refused, "pick.?carrier". `pick`'s own
  signature fixes the caller's type, as it fixes a declared `[A]`: `pick[A](?x: A, ?y) = ?y :-
  Summable[T = A], gt(?y, 0)` is refused, "pick.A", since the first decision. The fixture writes
  `pick[A](x: A, …)`; the row's subject, the tag, is unchanged.
- dapcn s2's `a_laws_introducer_keeps_wi582s_refusal`: a third report, "h.?U", for an introducer
  WI-582 already refused. The loader now marks a refused introducer's variable
  (`KnowledgeBase::note_refused_introducer`), and `quantified_bound_vars` skips it.

S3.2's back-out table predicted the first and the third ([E]). The four-file measurement above did
not run them.

**Found by review (2026-12-05): a rewrite of an occurrence kept the right side's `?p: Int64`.** The
loader strips a typed variable's mark from the head term and records its bound. It built the
equation's written right side, which the occurrence rewrite splices, without the strip: the mark
was stripped there only in a constraint's goals (`build_body_atom_occurrence_inner`). So the
resolver rewrote a rule body's `?r <=> pick(1)` to `?r <=> wrap(v: typed_var(42))`, where
`kb.simplify(pick(1))` gives `wrap(42)`. That path is `apply_eq_rules` on an occurrence goal, which
a search with `simplify: true` takes (`proof … by derivation` is one). Before the delay no such
equation fired. The same mark broke an older case: under `pk3(?a) <=> wrap(?a: Int64) @[simp]`, a
rule body or an operation body calling `pk3(5)` was refused at load ("type mismatch in
typed_var.apply … unknown functor"). The occurrence builder now strips the mark in an equation's
right side too. Rows: wi_8rjk8's `the_bound_that_waited_rewrites_an_occurrence_goal` and
`a_typed_variable_on_both_sides_is_its_variable_in_the_rewrite`; the table above, W.

**Left as written (user, 2026-12-05).** §5.3's "A guard's variables are quantified too. Its
requirement fixes them at each citation" is ahead of the build: a citation does not yet fix them in
the caller's column types (gap 5). WI-20261205-SQ17T makes it true, and its acceptance (5) is where it
must hold.

**Gate (2026-12-05, after the decision).** `scripts/test.sh`: 13 330 passed, 0 failed, 26 ignored.
`scripts/families.sh`: green. `ANTHILL_TEST_TWO_STEP_LOAD=1` (`anthill-core`): 12 241 passed, 0
failed. Two controls fail. They fail alike on HEAD (`eee2ed315`) and on `de776da66` (2026-12-01),
each built apart. `de776da66` is before this ticket's code, before WI-20261127-DAPCN's S2, before the
simp commits and before the four merges of origin/main: the same rows, the same messages. They were
recorded on main before this ticket and not ticketed: the oracle on 2026-11-17 (WI-20261117-22S8N),
the fresh rows on 2026-11-26 (WI-20261102-YX17K). Filed with the user as WI-20261205-ZJNDG.

- `ANTHILL_TEST_FRESH_LOAD=1`: 6 rows, 2ksaa's `a_sort_nothing_provides_is_its_own_provider`, four
  of 5cz9f's (`Additive.neg`'s dispatch, "no provider is chosen here: `ProjAdditive` … leaves `X`
  open") and 64272's `a_later_load_may_not_make_a_sealed_specs_member_a_row` (two `Monad` refusals
  where it expects one).
- `ANTHILL_TYPER_ORACLE=1`: nearly every load panics (`anthill-core`: 1 508 passed, 10 733
  failed). Typing three sealed stdlib bodies again rewrites
  them: `Delay.delayForce`, `List.foldLeft`, `List.foldRight`, each applying a function value. Ten
  rows report more findings; on those ten HEAD and this tree report the same 46, one of them a
  sealed rule of `PartialEq.eq`. So the oracle does not check this change's rule-body skip: it
  stops at the first load.

## S3.5 — measured (2026-12-05)

The census the plan asks for first: every run-time read of a type off a value in a rule, and what
the citation passed for the type it read. Measured on 38a8235e8 with a probe that changes no verdict
(a module `dapcn_s35.rs` and a hook at each read). It is kept out of the build, as a patch with
its runner and analysis scripts: `docs/measurements/060.1-section9/s35-probe.patch`, `s35-runs.sh`
(whose header says how to apply it, run it and read it), the back-out switches of S3.5a and S3.5b
with it. Read:
the full workspace under `scripts/test.sh` (13 386 passed, 0 failed, 26 ignored, with the probe
logging) and `scripts/families.sh` (green; no family reads a type off a value).

**How.** At each clause the resolver opens, the probe notes the variable each requirement read of
the clause names: a typed column's parameter read (S3.3) by its `out`, or a guard's carrier. At each
read of a type off a value it compares the type read with what the citation passed. The reads:

- R0: a fill reads the value's type, nothing passed (`apply_domain`'s fallback, which
  `domain_value_reads_by_this_thread` counts);
- R1: the typed head's guard `__domain_guard`, or a `domain` goal, pins the bound off the value
  (`pin_bound_from_value`);
- R2: a conformance check pins an open bound (`pin_bound_from_value_open`);
- R3: a derived `fill` pins its condition;
- R4: a `@[simp]` equation's typed variable. The bound is pinned, and the guard's dictionary looked
  up at the value's type (`typed_pattern_bounds_hold`). The load's firing (`simp_rewrite`) and the
  resolver's rewrite are counted apart;
- R5: a requirement read built from a value (`read_dictionary_into`).

A read is classed by what the citation passed for the variable it binds. A dictionary that names the
type the value gave **agrees**. One that names another type **disagrees**. One that names
`__any_type` there has **a wildcard part** (`sort_domain_dictionary_type`). A read whose `out` is
unbound was passed **nothing**. A variable with no parameter read is **a guard's carrier**, or
**no read's** (an inferred column, a written `domain` goal).

**Numbers.** No read is the standard library's, the examples' or anthill-todo's. Each is in a test's
program, and no spawned binary read one. 442 tests of 102 files read a type off a value. Each test is
counted once, in the first class that holds; the plain count is in brackets.

| class | tests | files | S3.5 |
|---|---|---|---|
| a guard's carrier, pinned by its column's check | 285 [292] | 74 | question 1 |
| nothing passed: S3.3's kinds 1–7 | 45 | 23 | S3.5b, c, d |
| a `@[simp]` guard where the resolver rewrites | 8 | 5 | question 2 |
| passed; the value disagrees | 8 [10] | 6 | the guard refutes it |
| passed; a wildcard part | 5 [6] | 2 | taken by default 9 |
| a `domain` goal at a variable no read names | 1 [3] | 1 | taken by default 10 |
| a derived `fill`'s condition | 2 | 1 | by design; rewritten |
| an operation's requirement read from a value | 2 | 2 | proposal 073's, not S3.5's |
| passed the type itself (a type with no domain) | 1 | 1 | bound to that type |
| an unnamed variable bound to a variable (nothing read) | 10 [18] | 2 | none |
| passed; agrees | 68 [116] | 29 | bound at the opening |
| the value's own variable bound to the parameter (nothing read) | 4 [22] | 2 | none |
| a `@[simp]` guard at load (the typer's types, no value) | 3 [4] | 2 | none |

**A guard's carrier: 292 tests.** `rule cmp[A](?x: A, ?y: A, ?c) :- WeakOrd[T = A],
WeakOrd.compare(?x, ?y, ?c)`. The column `?x: A` is under a guard other than `SortDomain`, so S3.3
gave it no parameter read (S3.3's taken by default 2). It keeps its conformance check `domain(?x,
A)` in front of the body. The citation passes the guard's dictionary, and binds `A` only where a
bracket fixes it (`carrier_j`). Everywhere else the check binds `A` off `?x`'s value. The specs are
test specs (`Desc` 63, `WeakOrd` 62, `PartialEq` 33, `Sp` 21, `Marker` 12, `Summable` 12, …). The
files: p7vp4 28, qmfc5 13, wi1040 10, wi837 10, 0rrqp 9, j9ssg 9, cbrd2 8, z2p21 8, and 66 more.

*Measured again with the column's `SortDomain` implicit* (question 1 (a); a switch of the probe,
`ANTHILL_DAPCN_S35_GUARDED=1`). The guarded column gets its parameter reads, as an unguarded one
does, and keeps its check. The reads run as no goal. Gate: 13 382 passed, 4 failed.

- At the clause's opening, the citation passed the read in 270 tests (77 files). It passed nothing
  in 68 tests (21 files) at a marked goal, and in 2 at a bare one.
- The check's pin, classed by the read: agrees in 247 tests, disagrees in 3, nothing passed in 67,
  no read in 2.
- The 68 are mostly an operation that holds the guard and not the domain, citing the rule at its
  own parameter: atvc1's `operation viaNot[A](x: A, y: A) -> Int64 requires WeakOrd[T = A] =
  notGreater(x, y).takeN(5).length()`. p7vp4 13, 0rrqp 8, atvc1 7, 5g28a 6, j9ssg 6, rydnv 5,
  cbrd2 6 in four files, v69ps 3, and 10 files with one or two. Of the citing sites, 121 are an
  operation's or a query's, 35 a rule body's goal.
- The 4 failures: wi1045's two rows and p7vp4's `a_body_less_operand_is_the_clauses_condition`
  assert the layout (one dictionary passed; one `find_dictionary` in the body). atvc1's
  `a_goal_in_a_connective_is_handed_on` raises when `viaNot` runs: its read was passed nothing.

**Nothing passed: 45 tests.** S3.3's census of them holds, by kind ("Measured over `anthill-core`",
S3.3):

- kind 1, the caller holds no `SortDomain` at its variable (§8.23): S3.3's 18, and s3's `outs` (an
  equation's bound variable, quantified since S3.4). Refused at load by S3.5d.
- kind 2, an operation's ground part with no domain: s33's no-domain row. S3.5b passes the type.
- kind 3, a goal no load typed: 22 tests, and cbrd2's `a_goal_no_load_typed_is_an_error_when_it_runs`
  (a raw goal at a guarded clause, an error by design). S3.5c.
- kinds 4 and 5: S3.5b's routes.
- kinds 6 and 7, by design: rows whose read is their subject (the scope row, S2's constraint guard,
  shed7's three). Each is rewritten to assert what replaces the read.

Two more than S3.3's 43: s2's `a_lambda_in_a_collection_is_typed_by_its_body` (an inferred column's
check, taken by default 10) and shed7's `a_typed_head_evidence_that_names_no_domain_is_a_fault`
(kind 7).

**A `@[simp]` guard: 12 tests, 8 where the resolver rewrites.** `rule tp: f[A](?x: A) <=> g(?x) :-
Summable[T = A] @[simp]`. A rewrite is no citation, so nothing is passed for `A`. The resolver binds
`A` off the matched value and looks `Summable` up at that type. At load the same code reads the
typer's types of the redex, not a value (4 tests). Where the resolver rewrites (8):

- `kb.simplify` of a term no load typed, 5: 582's `tparam_form_folds_guard_into_bound_and_fires`,
  `typed_pattern_checks_the_annotated_variable_not_a_sibling` and
  `typed_pattern_fires_when_carrier_provides_the_bound`; ak2aj's
  `a_genuine_typed_column_still_gates_a_rewrite`; pw9a0's `a_simp_equation_may_carry_a_compound_bound`;
- a rule body's goal rewritten under `simplify: true`, 2: 8dxvk's
  `equation_rhs_uses_the_carriers_separate_dictionary` and 582's `…_rewrites_at_both_sites`;
- the guard's witness, 1: 8j8ng's `a_variable_only_on_a_laws_right_side_is_its_conditions` (S3.4's
  delay). Its `?t` is the condition's, and the condition's typing fixes it at load.

**Passed; the value disagrees: 10 tests.** A value of another type reaches a clause cited at a type.
atvc1's `Wrap[T = Int64].el(?x)` opens `el(?x: T) :- src(?x)` over `src(1)`, `src(red)` and
`src("a")`; `src` is an untyped whole column (S3.4's taken by default 7), so all three are read. Today
the guard binds `T` to `Colour`, and the fill refutes `red` through `Int64`'s dictionary. With `T`
bound to `Int64` at the opening, the guard refutes it first: no answer moves (reasoned, not run).
0rrqp 1, atvc1 3, cbrd2 1, s2 3, pw9a0 1, v69ps 1.

**Passed; a wildcard part: 6 tests.** hwd8a 2 and shed7 1: a tuple's dictionary names the tuple as
`__any_type`, where the value gives `(Colour, Size)`. y9hsg 2: `Tally[T = __any_type]`, a parameter
that no condition of `Tally`'s block covers. One more of hwd8a's as a conformance pin.

**A `domain` goal at a variable no read names: 3 tests.** In each the check binds a variable nothing
else reads.

- wt8wg's `rule varBound(?x) :- ?x <=> [a()], domain(?x, List[T = ?e])`: a written goal, `?e` the
  body's.
- 582's `keepOpen(?p: Pair[A = Summable.T])`: `Summable.T` has no domain, so the column has no read,
  and its check binds the `B` it leaves open.
- s2's `firstOf(?fs, ?r) :- ?fs <=> [?f], applyAny(?f, ?r)`: an inferred column, `List[T = () ->
  ?X]`, which states no requirement (060.1 §8.1).

**The plan, in five sub-slices.** Each has rows that drive it, with back-outs measured at the rows.
Each runs the gate, the families, scaland and the load-recipe controls.

- **S3.5a — the clause takes its types from what its citation passed.** At the opening, each
  parameter read's variable is bound to the type its dictionary names (`sort_domain_dictionary_type`).
  A wildcard part is an open variable. A passed type is bound as itself. An absence binds nothing:
  the argument holds no value of the type. The guard, the check and the fill find the variable bound,
  and check. A tuple's dictionary names its components. Question 1's answer for a guarded column.
  Rows: the 116 that agree answer as before; the 10 that disagree are refuted at the guard.
- **S3.5b — the routes S3.3 left.** Kind 2: an operation's ground part with no domain passes the type,
  as a rule goal's does (eval takes a type where it builds a dictionary). Kind 4: a compound at a
  caller's variable is built from the caller's dictionaries (`List[T = E]` in `pickL[E]`), an open
  compound over the absence (`List[T = ?]`), a tuple from its components. Kind 5: a variable bound to
  a value at every instance passes the absence (`?l <=> [], lst(?l)`).
- **S3.5c — `kb.resolve` types its goals** (§8.24 (i), decided), and `kb.simplify` its term
  (question 2 (a), decided). It types them as a query is typed
  (`type_query_goals`, `route_query_goals`), and refuses a goal that leaves a type open. First,
  measure: every `kb.resolve` call of the workspace typed so, its refusals and its cost. Rows: kind
  3's 22 tests, bhcvt's 3 bare built columns, the 2 bare checks. cbrd2's
  `a_goal_no_load_typed_is_an_error_when_it_runs` flips: the goal answers as the query does.
- **S3.5d — refused at load** (§9 item 5; §8.23). A citation that fixes a typed column's variable at
  a type parameter of the caller, which the caller holds no `SortDomain` for. The refusal names the
  `requires SortDomain[T = …]` to write; for a sort's parameter it goes on the citing operation. Kind
  1's rows are rewritten so: 0rrqp's `BOX` writes `operation orderOf(p: Self) -> Int64 requires
  SortDomain[T = T]`. Measurement 3 is refused, and answers 1 with the requirement.
- **S3.5e — the reads deleted.** R0's fallback, R1's and R2's pins, R3's condition pin; R4, the
  rewrite reading the types S3.5c gives its term (question 2 (a)). A fill or a guard that finds its
  variable unbound with nothing passed is a fault naming the column. After S3.5a–d nothing reaches it. `domain_value_reads_by_this_thread` stays as
  the control: 0 in every row.

Then the kernel-language text. §5.3's "and with `?x` bound the clause reads it off the value's
type; with neither, the bound keeps §2's ladder (WI-20260911-5G28A)" is false after S3.5e. Its
replacement is proposed with the build.

**Taken by default (say if one should go otherwise).**

9. **A wildcard part stays open.** A part a dictionary names `__any_type` is an open variable at the
   opening, and the check binds nothing there: y9hsg's `Tally[T = ?]`. A tuple's dictionary names its
   components, so hwd8a's and shed7's tuples are no wildcard.
10. **A check binds no variable nothing was passed for.** An inferred column's (s2's `firstOf`), a
    part with no domain's (582's `keepOpen`), a written `domain` goal's own (wt8wg's `?e`). The value
    is checked at some instance of the variable, and the clause's variable stays as it was. Each of
    the three answers as before (reasoned, not run).
11. **The rows whose read is their subject** (kinds 6 and 7, shed7's condition pins) are rewritten to
    assert what replaces the read: the refusal at load, or the fault.

**Decided (user, 2026-12-06): question 1 (a), the implicit `SortDomain`.** A guarded column takes
its `SortDomain` as an unguarded one does: one parameter read per type variable, passed by every
citation, the column filling through it. A caller at its own `X` writes `requires SortDomain[T =
X]`, or is refused at load (S3.5d). Asked on the way, and answered from the record: no step goes
without trusted values. YFD7F's slot stays, and the read lets it reach a guarded column.

**Questions for the user.**

1. **A typed column under a guard other than `SortDomain`** (292 tests; S3.3's taken by default 2,
   left to S3.5). `rule cmp[A](?x: A, ?y: A, ?c) :- WeakOrd[T = A], …`. Once the check may not read
   `A` off `?x`, where does `A` come from?
   (a) Its implicit `SortDomain[T = A]`, as every typed column's (060.1 §9 item 6; 077 §9, "a `fill`
   or a `check` at `X` is a requirement on `X`"). The citation passes it, and the column fills as an
   unguarded one does. A caller at its own `X` writes `requires SortDomain[T = X]`, or is refused at
   load. Measured above: 270 tests pass it already; 68 tests' callers add the line.
   With the read, YFD7F's trust reaches the column too. Today a guarded column has no read, so no
   caller can hand it `__trusted(d)` (`trusted_columns.rs`, "NOT COVERED": "a column with no fill
   … which has no read to route to"). A rule-body goal that established the argument then passes
   the trusted slot, and the column runs no check. Trust spares the check, not the requirement: a
   trusted slot always wraps the dictionary (060.1 §8.18, user 2026-11-27), so the 68 callers add
   the line with trust or without. 077 S3b extends the evidence rule to an operation body's
   citation; that removes checks, not lines.
   (b) `A` is the type the guard's own dictionary names: `Descending provides WeakOrd[T = Int64]`
   names `Int64`. Nothing is refused, and the column keeps the builtin check until S3b. Against
   §8.12's "nothing stands for `T` by itself": the guard's dictionary would. And the column gets no
   read, so trust never reaches it.
   *Asked first with a third option, "(a) with S3b's trust built now, so most of the 68 need no
   line". Withdrawn the same day: it contradicts §8.18. Trust is not missing at any step: YFD7F's
   slot is in the tree, and `wi_yfd7f_trusted_columns_test` and `wi_yfd7f_unify_side_types_test`
   pass on it.*
2. **A `@[simp]` equation's typed variable where the resolver rewrites** (8 tests). A rewrite is no
   citation: nothing is passed for `A`.
   (a) The redex's type is the load's. `kb.simplify` types its term as `kb.resolve` types its goals
   (§8.24 (i)). The resolver rewrites a body's goal at the types its clause's typing gave it. The
   witness's `?t` is fixed by the condition's typing at load. Nothing is read off a value.
   (b) A rewrite keeps reading the matched value's type: the one place a type is read off a value,
   stated so in §5.3.
   (c) A typed equation fires only where the load typed the redex: `kb.simplify` of a raw term and
   the resolver's rewrite decline it.

**Decided (user, 2026-12-06): question 2 (a).** "Then this typing should be one for both methods.
So (a)." A term handed to `kb.simplify` is typed as `kb.resolve`'s goals are (§8.24 (i)), and as
a query from a file is. The rewrite reads its types off that typing, and nothing off the value.

Asked on the way: why code from a file and code from a call are typed differently. They are not
meant to be. Today a query is read in one of three ways:

- one the program wrote, from a file or the command line, is typed in full: a goal that leaves a
  type open is refused, and the types are written on the goals (`QueryReading::Written`);
- one a program builds at run time (`KB.execute`, a constraint's guard, a host's `refute`) is
  typed, but refuses nothing and keeps nothing; its types are read off its values when it runs
  (`QueryReading::Drained`). Such a query is often rebuilt from values, and a value has lost the
  type the program gave it: `tag3(e)` arrives as `tag3([], ?x)`;
- a term handed to `kb.resolve` or `kb.simplify` is not typed at all.

S3.5c makes them one typing. Its measurement counts first where a full typing refuses a run-time
query. One rebuilt from values may need the load's types to travel with it; not decided.

## S3.5a — built (2026-12-06)

Rows: `wi_dapcn_s35_types_from_the_citation_test`, unless named.

**What landed.**

1. **A guarded column fills through its own `SortDomain`** (question 1 (a)). The gate that kept a
   column under a guard other than `SortDomain` to its conformance check is deleted
   (`bound_states_a_requirement`). With it goes the KB's record of inferred column bounds
   (`inferred_column_bounds`): only that gate read it. Such a column gets one parameter read per
   type variable, as an unguarded one does, and its fill is built from them
   (`column_domain_dictionary`). A citation passes the guard's dictionary and the column's
   `SortDomain`. `anyOf[A](?x: A) :- Marker[T = A], true` cited at `Colour` fills the three
   colours; it gave one undecided answer before.
2. **The clause binds each parameter read's variable when it opens** (`resolve::bind_param_carrier`,
   in `bind_citation_reads`). The variable is bound to the type the passed dictionary names
   (`typing::sort_domain_dictionary_carrier_type`):
   - a part the dictionary names no type for is a fresh variable (default 9);
   - a type passed itself (a type with no domain, S3.3) is bound as itself;
   - an absence names nothing, and binds nothing.

   A type that does not unify with what the head match bound is a contradiction, and the clause
   does not open. The guard, the check and the fill then find the variable bound.
3. **A tuple's dictionary names its components**: `(Colour, Colour)`, not `__any_type`
   (`dictionary_named_type`, `tuple_component_dictionaries`). S3.4's fact keys keep the wildcard
   (`sort_domain_dictionary_type`, unchanged).
4. **A pin of a type off a value is counted** (`resolve::domain_value_pins_by_this_thread`), beside
   S3.3's count of fills that read one (`domain_value_reads_by_this_thread`). It counts R1's and
   R2's pins where they bind a variable. The rows hold both at 0; the control row shows a citation
   that passes nothing moves them.

**Rows rewritten** (each asserted the layout before the guarded column had its reads):

- wi1045's `sigma_dictionary`. A query at `probe[A](?x: A) :- Desc[T = A]` passes three slots: the
  guard's dictionary, nothing for the column's fill read, and the column's `SortDomain`. The fill
  read is filled only by a caller's evidence (WI-20261124-YFD7F). `load::query_passed_dictionaries`
  now gives `None` at a slot passed nothing; it panicked there, and only wi1045 reads it.
- p7vp4's `a_body_less_operand_is_the_clauses_condition`: `mk`'s body holds the guard, the fill and
  the `SortDomain` reads beside its condition.
- atvc1's `a_goal_in_a_connective_is_handed_on`. `viaNot` holds `WeakOrd[T = A]`, and now
  `SortDomain[T = A]` too. Without the line, the negand's read was passed nothing, and the negation
  floundered when `viaNot` ran. S3.5d refuses that at load.

**Not in S3.5a.** A tuple written in the goal routes nothing yet: `anyP((red, blue))` puts `P` at
no type (`guard_carrier_at_goal` reads no tuple literal), so nothing is passed and the guard pins
`P`. That is kind 4, S3.5b's. The row cites at a tuple through a column typed at it instead
(`viaPair(?p: (Colour, Colour)) :- anyP(?p)`), as hwd8a's `cited` does.

**Back-outs** (measured over `wi_tests`, 2026-12-06; one build, a switch per mechanism, removed
after). Each fails the rows it names and no other row of the binary. The control
(`an_operation_holding_no_sort_domain_passes_nothing`) passes under each, by design.

| | backed out | fails |
|---|---|---|
| G | a guarded column keeps its conformance check, and gets no parameter read | the guarded fill and the guarded binding; wi1045's two rows and p7vp4's, rewritten for the layout |
| B | the clause binds no variable from its dictionary at the opening | the guarded binding, the refutation, the tuple and the type itself, each by its pins |
| T | a tuple's dictionary names no components | the tuple, by its pins |

What the table does not show:

- [G] was measured twice. The first switch dropped the deleted gate's exception for an inferred
  column (a bound the clause's typing inferred keeps no check). Under it, atvc1's two `catchP`
  rows failed too: `a_callers_pattern_reaches_a_reify_through_a_rule` and
  `a_callers_wider_pattern_reaches_a_reify_through_a_rule`. With the exception put back, they
  pass, and the table's rows are what fails.
- Under [B] and [T] every row's answers pass, and only the pins tell: the guard pins the variable
  off each value, and the answer is the same. A value of another type is refuted either way, by
  the guard against the passed type or by the fill through `Int64`'s dictionary. Under [G] the
  guarded fill fails by its answers (one undecided `?_`, where the three colours were).

**Gate.** With the change and before the four rows were rewritten (the probe logging): 13 382
passed, 4 failed, 26 ignored. The four were those rows. With them rewritten, and the rows added:
`scripts/test.sh` 13 392 passed, 0 failed, 26 ignored (the probe logging, which changes no
verdict). `scripts/families.sh` green, no verdict moved.

**The census again, on this tree** (the same probe and classes as "S3.5 — measured"). 151 tests of
49 files read a type off a value; 442 did.

| class | tests | files |
|---|---|---|
| nothing passed (kinds 1–7) | 113 | 42 |
| a guard's carrier, pinned by its column's check | 0 | 0 |
| a `@[simp]` guard where the resolver rewrites | 8 | 5 |
| passed; the value disagrees | 0 | 0 |
| passed; a wildcard part | 0 | 0 |
| a `domain` goal at a variable no read names | 1 | 1 |
| a derived `fill`'s condition | 2 | 1 |
| an operation's requirement read from a value | 2 | 2 |
| an unnamed variable bound to a variable (nothing read) | 10 | 2 |
| passed; agrees | 0 | 0 |
| the value's own variable bound to the parameter (nothing read) | 9 | 3 |
| a `@[simp]` guard at load (the typer's types, no value) | 6 | 3 |

The 113 are S3.3's 45 and the guarded callers the measurement above found (68, now passed nothing
where the check pinned before). Kind 1 is most of them: 0rrqp 16, p7vp4 13, 5g28a 8, atvc1 8,
j9ssg 7, rydnv 5. "Passed; agrees" and "disagrees" are 0 because the clause binds the variable
when it opens, and the guard then pins nothing.

## S3.5b — built (2026-12-06)

Rows: `wi_dapcn_s35_types_from_the_citation_test`, its S3.5b section, unless named.

**What landed.**

1. **A goal carries the types its clause's typing puts its relation's columns at**
   (`typing::goal_column_types`). A rule body or a query is typed, and each goal it commits to
   gets its application with each argument at the type the typing gives it there. Where the
   column is typed, that is the column's type: the argument was met with it. Where it is not, it
   is the argument's own type. A slot at every instance of its type (060.1 §8.20) is written
   `__any_type`. The types are written on the goal (`NodeOccurrence::column_types`), in the terms
   of the stamps on the clause's leaves, and resolved where those are (`finish_clause_typing`).
2. **A goal's citation passes each typed column the dictionary at that type**
   (`stamped_param_at`, `stamped_type_route`). The callee clause's bound is met with the type the
   goal puts its column at, and the type variable is read off the meet:
   - `__any_type`: WI-857's absence;
   - a variable of the caller's: the caller's own read there, its parameter read or its written
     `SortDomain` guard;
   - a closed type: the dictionary built at load, or the type itself where it has no domain;
   - any other: its sort's dictionary over its parts', each part's as above. `List[T = __any_type]`
     is over the absence, `List[T = E]` over the caller's read of `E`, a tuple over its
     components'.

   S3.3's kinds 4 and 5 route so: `Wrap.el([])` and `Wrap.el(none())`, `anyP((red, blue))`,
   `pickL[E](?x: List[T = E]) :- Wrap.el(?x)`, `?l <=> [], lst(?l)` and `?o <=> ok(value: "s"),
   n2(?o)`. Each passed nothing before, and the guard pinned the type off the value.
3. **Kind 2: an operation's citation at a type with no domain passes the type**, as a rule goal's
   does (`relation::passed_type_route`, the route `__passed_type(T)`). Eval passes it as a term
   (`citation_requirements`). A type that holds a projection is not passed so
   (`passes_as_itself`). MEASURED: `x.T` in `op4(x: List, …)` is concrete to
   `instance_is_concrete`. It was passed as itself and bound as written, and `my_rule(x)`'s column
   refused `[a(), b()]`: 5g28a's `the_accepted_rigid_row_evaluates` raised. The rule goal's route
   applies the same test; no projection reaches it in the workspace (a probe hit, 0 in the gate).
4. **A typed query's goals keep their types** (an S3.4 bug). A query with a typed variable is
   typed twice: once reading its goals, and again, with nothing read, for the variable's own check
   (`refuse_misfitting_typed_variables`). The second typing settled nothing, and cleared the fact
   keys the first wrote. So `holder(?w: Wrap[T = Int64])` matched both facts, and the check
   refuted `wrap(red)`: the same answer, by another way. The check writes nothing now
   (`query_goal_var_types`' `stamp`). A drained query still settles nothing, and still clears
   what its goals carried, as before.

**Taken on the way.** A goal on a relation of the clause's own sort is written in the typing's
terms, not at the clause's own parameter as its S3.4 fact key is. MEASURED: written at the
clause's `T`, `again(?y) :- dom(?y)` in `sort Wrap[T]` passed `dom` nothing. `again` holds no read
at its own `T`; the column `?y` it does hold a read for is at the goal's copy. The shape route had
passed that read (atvc1's `a_citation_through_a_goal_that_leaves_a_parameter_free_is_refused`,
which still passed, its goal now reading the value).

**Rows.** Five new. s33's no-domain row is rewritten: it asserts the type is passed and nothing is
read (`an_operations_ground_part_with_no_domain_passes_the_type_itself`).

**Back-outs** (measured over `wi_tests`, 2026-12-06; one build, a switch per mechanism, removed
after). With none, 10 632 rows pass. Each fails the rows it names and no other row of the binary.

| | backed out | fails |
|---|---|---|
| S | the routing reads no column types: every goal by its arguments' shapes | the four routing rows, each by its pins and reads |
| P | an operation's citation passes nothing at a type with no domain | s33's no-domain row, by its count |
| Q | the typed variables' check of a query writes its goals' types again, which clears them | the typed query row, by its count of clauses matched by type |

The projection test of `passes_as_itself` has no switch. Without it, 5g28a's
`the_accepted_rigid_row_evaluates` raised (measured while building, above). The row says so.

**Left.**

- A goal its clause does not commit to carries no column types: one under `not`, in a branch of
  `|`, in a quantifier's body. It is routed by its arguments' shapes, as S3.3 routed every goal.
  S3.4's fact keys have the same gap. In the gate, 60 tests route such a goal: k4jgc's 18
  (`not(below(1, 5))`), yfd7f's 11 (`memU`'s goal in a branch), h6323's 7
  (`not(genHas(a(), "b"))`), and 13 files with one to four.
- A goal no load typed carries none either: a goal built at run time, a raw `kb.resolve` goal, a
  drained query's (kind 3). S3.5c types them.
- A caller's variable it holds no `SortDomain` for (kind 1). The column types name the variable,
  and nothing is passed: 53 tests. S3.5d refuses it at load.
- Two goals put no column at a type their callee's bound reads (`open`): s2's
  `a_base_clause_at_an_instance_leaves_the_column_open` and wf14z's
  `two_clauses_of_different_sorts_are_of_some_type_for_a_rule_goal_too`. Nothing is passed, as
  before.
- From the review, not measured:
  - A goal in a recursion cycle gets its column types from a trial copy of the typing
    (`refuse_unfixed_cycle_goals`). A variable the copy binds otherwise matches no leaf stamp,
    and the goal passes nothing.
  - `stamped_param_at` skips, without a word, a bounded column with no head slot, or one the
    stamp lacks. Making them loud waits for S3.5c, where every goal carries a stamp.
- The review's other point did not reproduce. It said a half dictionary (a compound over a read
  passed nothing) is bound as the clause's type. In its scenario (`pickAt[A]` with no
  `SortDomain` at `A`, citing `pickL`), nothing but a dictionary reached `bind_param_carrier`,
  and the citation answered as before.

**Gate.** With the probe and the switches out: `scripts/test.sh` 13 397 passed, 0 failed, 26
ignored. That run held one more row, for the review's half dictionary; it did not reproduce and was
taken out, and the 51 rows of s33–s35 pass after. With the probe logging, which changes no
verdict: `scripts/families.sh` green, no verdict moved; `ANTHILL_TEST_TWO_STEP_LOAD=1`
anthill-core 12 308 passed, 0 failed, 9 ignored (the recipe observed). scaland not run: no Scala
source and no standard-library file changed.

**The census again** (the same probe and classes, over the workspace). 146 tests of 47 files read
a type off a value; 151 did after S3.5a.

| class | tests | files |
|---|---|---|
| nothing passed (kinds 1–7) | 104 | 39 |
| a `@[simp]` guard where the resolver rewrites | 8 | 5 |
| a `domain` goal at a variable no read names | 1 | 1 |
| a derived `fill`'s condition | 2 | 1 |
| an operation's requirement read from a value | 2 | 2 |
| an unnamed variable bound to a variable (nothing read) | 10 | 2 |
| the value's own variable bound to the parameter (nothing read) | 13 | 4 |
| a `@[simp]` guard at load (the typer's types, no value) | 6 | 3 |

Nine tests left "nothing passed", and none entered: s33's no-domain row (kind 2), s2's
`a_value_at_every_instance_bound_to_a_variable_fixes_the_slot` (kind 5), s3's
`an_aliass_tie_is_kept`, nekr0's `both_orders_answer_through_a_citation`, prva2's two slot-route
rows, shed7's `a_type_variable_bound_decides_every_value_it_is_handed` and
`a_type_with_no_domain_is_checked_not_refused`, and wf14z's
`a_typed_head_admits_a_value_whose_part_its_bound_fixes`. Of the 104 left, 80 hold a goal whose
citation marker passed its column nothing (kind 1: S3.5d), and 18 a goal that rode none (kind 3:
S3.5c). The column types route a goal in 407 tests at a closed type, and in 56 to a caller's own
read.

## S3.5c — measured (2026-12-06)

What S3.5c would refuse, route, move and cost, before it is built. Measured on 2af448b41 with a
probe kept out of the build: `docs/measurements/060.1-section9/s35c-probe.patch`, with its runner
`s35c-runs.sh` and `s35c-census.py` (the runner's header says how to apply, run and read them).
Each run is the full workspace under `scripts/test.sh` (anthill-core at opt-level 2), with one
switch, so a moved row names its switch:

- `observe`: a goal no typing reached, handed to `resolve_with_stats`, `resolve_goals_with_stats`
  or `resolve_goals_with_truncation` from outside the resolver, is typed as a written query
  (`QueryReading::Written`) on a copy, and runs as before. So is a drained query
  (`type_query_goals` at `QueryReading::Drained`). 13 386 passed, 11 failed, 26 ignored. The 11
  are the flatness rows (n20ez's six, j0rm4's, 9wvt7's, 7ypgm's three): the copies interned what
  they count.
- `typed-doors`: the door's goals are typed for real, and the typed goals run. A refused query runs
  as before. 13 379 passed, 18 failed.
- `typed-strict`: as `typed-doors`, but a refused query does not run. It answers nothing, and the
  refusal is reported as a run-time fault is (`ResolveStats::errors` and `faults`, the search
  incomplete). 13 357 passed, 40 failed.
- `typed-drained`: a drained query is typed as a written one, and keeps its drained reading where
  the written one refuses. 13 386 passed, 11 failed: observe's 11.

In every run the term handed to `kb.simplify` is typed, as it was handed in, as eval types a
host's call (`anthill.host.call`). That is how a file types an operation body. The typer's own
searches (`gamma.rs`, `sort_goals.rs`) are not typed and not counted.

**Who hands the resolver goals no typing reached** (`typed-doors`; calls, with tests in brackets).

| caller | typed | refused | already typed |
|---|---|---|---|
| tests' helper `query_unary` (`rel(?x)` built from a name) | 2 577 (1 096) | 42 (14) | – |
| a test's own line | 501 (331) | 15 (10) | 1 542 (488) |
| `extent::read_facts_resolved` | 813 (170) | – | – |
| the `@[simp]` guard (`simp_rewrite::guard_verdict`) | 39 (18) | 50 (12) | 15 (8) |
| anthill-cpp-gen's `realizes_effect` | 54 (22) | – | – |
| a constraint's `forall` guard (`eval_forall_guard`) | 52 (26) | – | 9 (3) |
| `proof_verify::discharge_by_derivation` | 9 (9) | – | – |
| anthill-core's unit tests | 171 (79) | – | 8 (8) |
| the CLI's query (`run_query`, typed as written) | – | – | 137 (135) |
| the pattern helpers, `resolve_with_messages`, `undecided_causes` | – | – | 581 (228) |
| a constraint's count and negation guards (drained) | – | – | 186 (114) |

In all, 4 323 calls of 1 750 tests hand the resolver goals no typing reached. Typed as a written
query, 4 216 type and 107 (35 tests) are refused. Three gain a citation marker. 3 072 (1 387
tests) gain a stamp, a fact key or a column's type: they select facts at the type the typing
fixes, where they matched at every type (S3.4, S3.5b).

**What typing them moves** (`typed-doors`): 18 rows, in four kinds.

1. Ten rows whose subject is the raw reading. Each moves as the plan says it should.
   - cbrd2's `a_goal_no_load_typed_is_an_error_when_it_runs`,
     `a_value_no_load_paired_is_an_error_when_it_runs` and
     `a_goal_built_at_run_time_is_passed_nothing`: the goal answers, as the query does.
   - dk0qj's three run-time goals: each answers definitely, and no dictionary is derived from a
     value (`derived: 0`, was 2).
   - s4d63's `a_query_goal_is_passed_its_dictionary`: passed, not derived.
   - cynpe's three: `Conv.tag("km")` reads `A` off the one provision, as the clause has since
     CXR5B, and answers 3. They ask an unreduced call at run time, and a raw goal no longer
     reaches one.
2. Four rows read an answer as a term. A typed goal answers on its occurrence (`Value::Node`):
   `nonvar_residualizes_when_permanently_unbound`,
   `a_projection_binding_its_own_receiver_var_is_refused`, typing_test's
   `field_access_entity_extracts_field` and wi635's `omitted_field_var_freshens_per_match`. The
   value is right (wi635's is `1`). The rows call `expect_term`, or match `Value::Term`.
3. One wrong answer: map_keys's `the_laws_guard_compares_at_the_maps_key_type`. `literal()` answers
   `false`; it should answer `true`. The law's guard `neq(?k, ?k2)` is typed at the redex, at the
   map's `K`. That typing is written on the call's classification, and the goal has no citation
   marker. So the probe took the goal for untyped and typed it again as a query. The typing refused
   it (`neq`'s `PartialEq` at a type nothing fixes), but it had already rewritten the call's
   classification. The guard then compared the keys by their structure, and the law fired.
4. Three flatness rows, 7ypgm's. Typing a raw goal at each call interns its fresh type variables:
   2 to 6 entries a call (`a_head_match_over_an_entity_goal_interns_nothing`: 6).

**What a refusal moves** (`typed-strict`). 40 rows: `typed-doors`' 18 less map_keys, and 23 more.

- 14 rows ask `query_unary`'s `rel(?x)` at a relation whose column holds a type parameter, and
  get no answer: bhcvt's three, shed7, kpbvx, qv5w5, s33, s34, 9wvt7's two, wi936, wi582's member
  row, cbrd2's stream row, 8rjk8's indexed-seq row. A file refuses the same query; each row writes
  the type.
- 8 rows' subject is a run-time verdict on a goal the typing refuses: gfs6a's four, nar1x, wi1043,
  wi1044's backtracked receiver, wi879. Each expected an undecided, conditional or faulted answer.
  One, gfs6a's `a_body_that_never_reads_the_slot_runs`, expected an answer from a call a file
  refuses.
- 1 row, 8rjk8's `a_value_guard_and_a_requires_guard_compose`. The `@[simp]` guard is rebuilt and
  refused, so the law declines.

map_keys passes again. Its guard is refused, the law declines, and the map answers by `K`'s `Eq`.
The other nine map rows of the guard pass the same way. The guard reads only the answers, so a
refused guard reads as a false one.

**The refusals** (107 calls, 35 tests).

- The `@[simp]` guard, rebuilt at each fire from the law's condition: 50 calls, 12 tests (the map
  rows: map_keys, 4dyr6, pwk0x's four, qj6x1's two, brt4y, map_builtins; 8rjk8's two). Each
  is `neq` at a type nothing fixes. The guard was typed at the redex, and the rebuilt goal lost it.
- `query_unary`'s `rel(?x)`, over a relation whose column has a type parameter: 42 calls, 14 tests.
  "Left open" in 10 (shed7, bhcvt's three, 8rjk8, kpbvx, 9wvt7, s33, s34, qv5w5), and "a value
  whose sort provides" in 4 (wi936, wi582, 9wvt7, cbrd2). A file refuses the same query; the row
  writes the type.
- A test's own goal, 15 calls of 10 tests. Its subject is a run-time fault or an undecided answer,
  and the typing refuses the goal first: gfs6a's four (a requirement no provider answers), nar1x,
  wi1043 (a call nothing can run), wi1044's two (an ambiguous dispatch, a receiver at a type nothing
  fixes), wi1037, and wi879 (`gt` of a `String` and an `Int64`).

**Drained queries** (`typed-drained`): 1 412 calls. Typed as written, no row moves. 514 calls of
318 tests gain stamps the drained reading does not write. The written reading refuses 10 calls of 4
tests that the drained one takes, each "left open":

- 0rrqp's `tag3` (`KB.execute`), the query `tag3(e)` rebuilt as `tag3([], ?x)`;
- s33's `tagV` under a `not`, a `forall` and a `|` (`KB.execute`, a constraint's guard);
- 76kzn's `applies`, at an effect row;
- s2's guard, `tagV` and `held`.

Each was typed where it is written, at load. The value it is rebuilt from has lost the type that
fixed it there.

**Where no typing can run today.** The `&self` doors (`resolve_lazy*`) cannot type. 1 221 calls
reach them, 1 038 with typed goals and 183 without (internal callers capped at 20 a test):

- the goal under a `not` (`step_naf`: 76 calls, 30 tests) and the proof sub-searches
  (`prove_rule_predicate` 32, `step_sld_proof_of` 3). Each is a part of a query typed as a whole;
  it takes the types the whole's typing gives it. That is S3.5c's own item, the goals under `not`,
  `|` and a quantifier.
- `KB.execute` from a program: anthill-stl's `execute_at` (31 calls, 21 tests) and
  `execute_logical_query` (25, 18), not typed at all; eval's `kernel_not` (3). These are the drained
  question below.

**`kb.simplify`.** 68 calls, all from tests. Typed as a file types an operation body: 29 type,
39 are refused. A file refuses the same terms. Loaded as written,
`operation f() -> Int64 = keep(5, 7)` and `= Lib.pick(2, 9)` are refused with the probe's words;
`= Lib.pick(9, 2)` loads, the load's rewrite firing.

- A call of an operation only a guarded law defines, where the law declines: 16 calls, 8 tests
  (8rjk8's five rows, 7nbzx's two, 8dxvk). Nothing can run it.
- A law of a spec, at a carrier that does not provide the spec: 12 calls, 8 tests (wi582's three,
  rule_head_bound, wi743, ak2aj, pw9a0, wi283). `keep(5, 7)` at `Int64`, with no `provides Lib`.
- An argument that does not fit, on purpose: 5 calls, 4 tests (wi596's two, wi582's sibling row,
  8rjk8's compose row).
- A unit test's hand-built term, over symbols a file cannot write (`f`, a bare `add`): 5.
- simp_defined_call's rewrite limit, the typer's check that a rewriting ends: 1.

16 tests rewrite with a typed equation (R4). In 5 every term they hand it types, and the rewrite
can read its types off the typing. In 11 a term is refused, and those rows are rewritten.

**Cost.** Typing the door goals no typing reached took 0.53 s of the suite, beside 6.8 s of running
them. `query_unary`: 0.33 s beside 2.1 s, a median of 94 µs a call. The `@[simp]` guard: 43 ms
beside 27 ms, a median of 327 µs, more than its search. cpp-gen: 10 ms beside 4 ms.
`read_facts_resolved`: 24 ms beside 83 ms. The 1 412 drained queries typed as written: 0.32 s (the
drained typing they have today was not timed apart). The 68 simplify terms: 49 ms beside 32 ms of
rewriting.

**Taken by default (say if one should go otherwise).**

12. **A typed query is a type.** The typer returns it; the lazy doors and the resolver's internal
    entry take only it; `kb.resolve` and the `&mut` doors type a raw goal and hand on the typed
    query. A goal is not told typed by looking at it: the map_keys guard is typed with no marker,
    and was typed again. The `@[simp]` guard, a clause's body and a constraint's guard hand on what
    their typing gave them.
13. **A row that reads an answer reads it through the view** (`TermView`): the four rows of kind 2.
14. **A row whose subject was the raw reading asks the typed one.** cbrd2's three answer; dk0qj's
    and s4d63's are passed their dictionaries. cynpe's three need a call the typing admits and no
    provider answers at run time. The build looks for one; if there is none, their subject is the
    refusal at load, and the rows say so.
15. **A `kb.simplify` row whose term a file refuses is rewritten to one a file takes.** A law of a
    spec is asked at a carrier that provides the spec. A law-defined operation gets what runs it
    where the law declines. A unit test declares its symbols. The typing has no exception for a
    law: one typing (question 2 (a)).

**Questions for the user.**

3. **How a refused raw goal reaches its caller.** A raw goal typed at the door can be refused, as
   a file's query can.
   (a) **As an error.** `kb.resolve` and the `&mut` doors return the refusal as an `Err`, as
   `KB.execute` does (`LowerError::QueryRefused`). The typed query's own door cannot be refused, and
   keeps its signature. About 570 call sites change, most of them in tests: `resolve` 470,
   `resolve_with_stats` 69, the `_goals` doors 31.
   (b) **As a run-time fault**, as `typed-strict` does: no answers, and the refusal in
   `ResolveStats::errors` and `faults`. No signature changes. But `kb.resolve` returns only the
   answers, so a refusal reads there as "no answer". `typed-strict` shows it: the refused `@[simp]`
   guard read as a false one, and 10 of its 12 rows passed.
   Recommended: (a). (b) is silent wherever the stats are not read.
4. **A query rebuilt from values.** A constraint's guard is lowered again from the constraint's
   value at each check. `KB.execute` lowers the query value a program hands it. Today both are typed
   in the drained reading, or, through anthill-stl, not at all.
   (a) **The load's typing travels with it.** A guard runs the goals its `⊥ :- …` clause was typed
   to at load, opened at the row's values; it is not lowered again. A query value the program wrote
   holds the goals the load typed where they are written. Only a query assembled at run time from
   parts is typed where it runs, as written, refusals included. s2's row already says this:
   `a_constraint_guard_is_decided_as_its_clause_was_typed`.
   (b) **Each is typed as written where it runs**, from its values. The four tests above are refused
   (0rrqp, s33, 76kzn, s2: 10 calls). A guard is checked at the types its rebuilt goals fix, not at
   those its clause was typed at.
   Recommended: (a).
5. **The store, when the same raw goal is asked again.** Typing a goal interns its fresh type
   variables, 2 to 6 entries. The store is monotone (WI-SPGBP), so a goal typed at every call grows
   it at every call.
   (a) **A raw query's typing is kept**, keyed by its goals, until the next load. Asked again, it is
   not typed again. 7ypgm's three rows hold as written: each measures from the second call.
   (b) **Typed at every call.** The store grows with each call. 7ypgm's rows type their goals once
   and run the typed query.
   Recommended: (a). Not offered: a typer that interns nothing, as the resolver's links stopped
   doing in n20ez. That is a change to the whole typer.

**S3.5c's build, as measured.** In this order, each step with its rows and its back-outs.

1. The typed query (taken by default 12). The `@[simp]` guard, a clause's body and a constraint's
   guard hand on what their typing gave them.
2. The raw doors type their goals (questions 3 and 5).
3. A goal under a `not`, a `|` or a quantifier takes the whole's typing. `step_naf` and the proof
   sub-searches run typed goals.
4. The drained reading goes (question 4): `KB.execute` in anthill-core and anthill-stl, and the
   constraint guards.
5. `kb.simplify` types its term (question 2 (a)), and the rewrite reads R4's types off that typing.

Rows: the 18 and the 23 above, the 4 drained, and the 26 tests whose `kb.simplify` term a file
refuses.

**Decided (user, 2026-12-06): questions 3 (a), 4 (a) and 5 (a).** "Yes, all three."

- A refused raw goal is an `Err` from `kb.resolve` and the other `&mut` doors, as `KB.execute`
  returns it. The typed query's own door cannot be refused.
- A query rebuilt from values carries the load's typing. A guard runs the goals its clause was
  typed to. A query value the program wrote holds the goals typed where they are written. Only a
  query assembled at run time from parts is typed where it runs.
- A raw query's typing is kept, keyed by its goals, until the next load.

## S3.5c — built (2026-12-06)

The resolver runs goals a typing gave, and nothing else (060.1 §8.24 (i), §9 item 5). Items 1 to 4
of the build are built, in the order measured. Item 5, `kb.simplify`, is built after them ("S3.5c
item 5 — built", below).

**What landed.**

1. **A typed query is a type** (`kb/typed_query.rs`, `TypedQuery`; taken by default 12). The typer
   returns it: a written query's (`convert_query_terms`), a raw goal's (`type_query`). The lazy
   doors (`resolve_lazy`) and the typed doors (`resolve_typed*`) take only it. What hands on a
   typing it already has says so (`TypedQuery::from_typing`): a clause's body opened at an
   answer's values, a `@[simp]` guard typed at its redex, the goal under a `not`, a proof's
   sub-goal. The typer's own search over the relations its declarations are stored in is
   `TypedQuery::typers_own`.
2. **The raw doors type their goals** (questions 3 (a), 5 (a)). `kb.resolve`, `resolve_with_stats`
   and the `_goals` doors type the goals as a written query's, and return a refusal as an `Err`
   (`QueryRefused`, in a written query's words). The typing is kept, keyed by the goals, until the
   next load (`typed_query_cache`, dropped by `invalidate_rule_goal_columns`).
3. **A goal under a `not`, a `|` or a quantifier takes the whole's typing.** The walk opens a
   scope where a goal's commitment ends (`GoalScopes`): each branch of `|` its own, one for a
   negand's or a quantifier's slots, one for a discharge's parts, and the scope around for a
   conjunction's. It records each goal on a relation, and each goal over an entity's facts, in its
   scope (`ScopedGoals`). Once the clause or the query is typed, each scope is read on a copy of
   the typing around it (`settle_scoped_goals`). Its goals are met with their columns there, and
   their fact keys and column types are read on that copy and written on them, as the clause's own
   goals' are. A goal over an entity's facts in a scope is at a fresh instance of its sort, as a
   committed one is: a goal is no value, and `not`'s declared `query: Term` is not its type.

   Nothing is refused in a scope, as before: §9 holds the goals a clause commits to. A goal in a
   scope that fixes no type selects its facts at every type, and passes nothing. An argument that
   does not fit its column fixes nothing there: the goal is read at the columns the rest of it
   leaves, each column met alone. Measured: 28 such goals in anthill-core, each a fixture that
   misfits on purpose (yfd7f's `flt(?v)` in a branch and `not(anyBranch(3.5))`, wf14z's branch and
   negation, atvc1's `not(Wrap[T = Int64].el("a"))`). `step_naf` and the proof sub-searches need no
   change: the negand they hand their sub-search is the stored one, routed by the load.

   S3.5b's two skips in `stamped_param_at`, closed. Neither fires in the suite. The first is
   reachable from a file all the same: a typed variable inside a head argument, `rule
   nested[T](wrap(?x: T)) :- true`, loads and runs, and no column's bound names `T`. Its bound was
   skipped, the goal passed nothing, and the fill read `T` off the value. Now the argument is typed
   with each typed variable in it at its bound (`Wrap[T = T]`), and that type is met with the type
   the goal puts the column at. The second, a slot the goal's column types lack, is a goal whose
   shape is not the clause's head: named so (`StampedAt::NotItsHead`), and passed nothing.
4. **The drained reading goes** (question 4 (a)), and `QueryReading` with it.
   - A quantified constraint's goals are typed as one query at load (`type_constraint_goals`;
     decided below). Its guard runs them: the condition's, then the body's at each binding
     (`GuardGoals::Written`, `ConstraintTyping`). A constraint the typing refused is not checked.
   - A relation an operation body cites carries its goal as typed there (`Value::Relation`'s
     `typed`). `project` and `rename` keep it. `negate`, `union`, `where`, `join` and `fix` build
     a query at run time, typed when it is drained, as written.
   - `KB.execute`, in anthill-core and anthill-stl (`execute_at`), types the query as written. A
     refusal is `malformed_query`, and nothing is searched.
   - A host's guard (`KB.add_guard`) is lowered and typed as written, as before.

**Decided (user, 2026-12-06): a quantified constraint is one query, with no clause** ("Query, no
container"). Question 4 (a) had a guard run the goals its `⊥ :- …` clause was typed to. Nothing
resolves `⊥`, so that clause was never used as a clause. A quantified constraint's goals are typed
as one query instead, as λProlog reads `∀x. C(x) ⊃ B(x)`: a goal, not a clause. The binder is one
variable, and the condition and the body type it together (option (a)). So a type the body fixes
narrows the range. A denial keeps its clause: it is a rule body with the head `⊥`.

**A constraint's goals are held to what a rule body's goals are held to** (kernel-language §6.2),
where a written query's are held to §9 alone. Each check below, which its `⊥ :- …` clause had as a
rule and lost with it, is read for the constraint's goals:

- a domain goal at a type nothing fixes: the walk's findings, as `finish_clause_typing` reports a
  clause's;
- every late position that does not fit (a query's types nothing);
- a goal's argument that does not fit its relation's column (the query arm of
  `settle_late_positions`). FOUND building the rows: `forall ?x: isInt(?x) -: isColour(?x)` loaded
  and was reported violated by `wrap(1)`, where its rule twin is refused;
- a `===` or `!==` goal's two sides at types that do not meet (`settle_equality_sides`). FOUND so:
  `forall ?x: num(v: ?x) -: ?x === "a"` loaded and was violated, and the `!==` form loaded and held;
- a call that performs an effect, and a function handed over that performs one (the dispatch walk);
- a variable's written type, its bound (`settle_constraint_bounds`);
- one variable at two declared types (`contradictory variable types`);
- the goal readings and names-nothing checks (`check_rule_body_goals`,
  `check_rule_body_goal_readings`).

Probed and covered by the query typer's own refusals, so not read again: a spec call at a carrier
nothing provides (`check_rule_body_requirements`, WI-642's fixture), and an operation's `requires`
at a carrier that provides nothing (`check_rule_body_operation_requires`, NR6FJ's).

A refusal names the constraint: `in chk.goals (constraint)` (`TypeErrorContext::Constraint`). A call
at a type nothing fixes says "a constraint has no caller to pass the dictionary". A misfit at one
goal's place keeps its own context, as a rule's does (`type mismatch in isColour._1 (rule-column)`).

A constraint's written type may leave a parameter for its goals to fix, as decided at S3.4 (s3's
`holds`, `no ?x: pl(?x: List), q(?x), ?x = [7] -: true`, `q` fixing `T` at `Int64`). A query's
typed variable that leaves one unwritten is refused. Tried in this build, a refusal of the
constraint's moved that row, and was taken out.

Where the guard has no typing: one checked before any typer run (a load that stopped before its
typer) says its goals are not typed (`LowerError::ConstraintNotTyped`). A fact asserted under a
constraint the load refused is rejected.

**Rows.** New: `wi_dapcn_s35c_scoped_goals_test` (item 3), `wi_dapcn_s35c_constraint_query_test`
(the constraint's checks and its guard). Moved:

- s2's `qq`, `forall ?x: tagV(?x) -: isInt(?x)`, holds: `isInt` fixes `tagV`'s `T`, and `wrap(red)`
  is not asked (was violated by it). `typedOne` holds. `open`, `forall ?x: tagV(?x) -: true`, is
  refused at load.
- s33's three quantified constraints had the body `isInt(?x)`, which now fixes `?x` for the
  condition. Their body fixes nothing now (`-: true`). The two whose condition holds `isInt` in a
  scope (a branch, a quantifier's body) are refused: the scope fixes nothing around it. The
  control, whose condition writes `isInt(?x)` as a conjunct, loads. s33's negand row: `KB.execute`
  of `tagV(?x), not(isInt(?x))` is refused where it runs.
- cbrd2's constraint at a type nothing fixes: one refusal, naming the constraint.
- g8e02's two labels: `positive` is a denial now, `?x > 0 :- p(?x)`. A quantified constraint stores
  no goals clause.

**Back-outs** (measured over `wi_tests`, 2026-12-06; one build, a switch per mechanism, removed
after). With none, 10 640 rows pass, and 10 643 with the three W rows. Each fails the rows it
names and no other row of the binary.

| | backed out | fails |
|---|---|---|
| Q | a constraint's guard runs its goals untyped, lowered as before | 15 rows in 8 files: cbrd2's constraint rows (5) and its stream pairing, kdhqq's two, s2's two guard rows, this step's two guard rows, s3's quantified bounds, fdpj8's op-call guard, s4d63's guard goal |
| C | a scope is not read: its goals are routed by their arguments' shapes and matched at every type | the three scope rows: a tuple in a scope, a written query's scope, a branch's goal over facts |
| N | a typed variable inside a head argument is skipped | its row |
| WB | the branches of `\|` share one scope | `two_branches_type_one_variable_apart` |
| WN | a negand, a quantifier's body or a discharge inside a scope is read in that scope | `a_scope_inside_a_branch_is_a_scope_of_its_own` |
| WS | S3.3's reading of a query's scopes for its variables' types: every goal read where its connective stands | `a_goal_in_a_branch_types_no_call_outside_it` |
| L1 | a constraint's constructions are not judged (`judge_construction_instances`) | 0jwyf's domain goal at a lambda type in a constraint |
| L2 | a constraint's findings are kept as a query's are | 0jwyf's row, and the comparison row |
| L3 | the dispatch walk does not read a constraint's goals | 76kzn's three: an effectful call, a function handed over, a refused constraint not checked |
| L4 | a constraint's bounds are not settled (`settle_constraint_bounds`) | s2's `a_constraint_guard_runs_the_goals_its_typing_gave` |
| L5a | `check_rule_body_goals` does not read a constraint's goals | 76kzn's `a_constraint_goal_is_typed_and_name_checked` |
| L5b | `check_rule_body_goal_readings` does not read them | 76kzn's two goal-reading rows |
| L6 | one variable at two declared types is not refused | the contradiction row |
| L7 | a constraint's refusal is named as a query's | cbrd2's `a_constraint_at_a_type_nothing_fixes_is_refused_as_its_clause` |
| L8 | a refused constraint's guard holds | a fact under a refused constraint |
| L9 | a guard with no typing types its goals where it runs | a guard checked before any typer run |
| L10 | a constraint goal's argument that does not fit its column fixes nothing | the column row |
| L11 | a constraint's `===` and `!==` sides are not compared | the comparison row |
| R | a cited relation's goal is typed again, as written, when it is drained | 0rrqp's `a_bound_at_the_callers_parameter_is_checked_through_its_domain_only` (refused, `tag3`'s `T` open); s33's `a_fill_with_nothing_passed_reads_the_value`, by its count |
| X | `KB.execute`, and the drain of a relation a combinator builds, run the query untyped | 81 rows in 25 files: the relation algebra's (wi714, wi727, wi729, wi730, wi731, wi739, wi762, wi1127, yqb1y; 46), c6vn0's 7, aagb8's 7, cbrd2's typed execute and condition rows (4), vtkq4's 3, and one to two in eight more |
| B7 | a quantified constraint's goals clause takes the constraint's own label | g8e02's two label rows |

The W switch of the first run failed no row. It backed out three things at once, and at the top of
a clause a connective's slots are one scope either way. It was split, and a row written for each.
The first rows written for WN failed with no switch: a branch's `?y <=> wrap(v: green)` fixes the
head's column, and the citation passes that type to every branch. They now have a branch that
answers nothing (`| false`). WS is S3.3's mechanism, not S3.5c's. Since S3.5c no row drove it:
the typing's scopes refuse s33's scope row first. The WS row asks a rule's goal in a branch; a
goal over an entity's facts there does not leave `?x` open (Left).

The first run of L6 ended in a SIGSEGV after 96 s, with no stack-overflow message, while wi285's
deep-nesting row (the binary's longest, two minutes) was running. Run again, L6 failed its one row
and no other, and wi285's row passed. Not reproduced; seen once.

**Left.**

- ~~**Item 5, `kb.simplify`**~~: built ("S3.5c item 5 — built", below).
- ~~**A written query is held to §9 alone.**~~ Built: a query is typed as a clause with no caller
  ("S3.5c item 6 — built", below). Was: a goal's argument that does not fit its column, a `===`
  side that does not meet the other, any other position that does not fit: each types nothing in
  a query (the CLI's, `KB.execute`'s, a raw door's), and is refused in a constraint's goals.
- **A goal over an entity's facts in a scope types its variables for the whole clause.** The walk
  types its construction in the clause's own typing, as a value is; only its fact key is read in
  its scope. So `(num(v: ?x) | true), PartialOrd.gte(?x, ?x)` is typed at `Int64`, where a rule's
  goal in the branch, `(numR(?x) | true)`, leaves `?x` open and the query is refused (MEASURED,
  writing the WS row). §5.3 says such a goal types its variables for itself alone. Older than
  S3.5c: S3.4 typed the construction so too.
- **A sealed load's quantified constraints are typed again at each later load**
  (`constraint_goals_to_type` asks no seal question). A sealed rule body is typed once, and a later
  load that changes how it reads is refused (`ChangesSealedCode`); a constraint has no such check.
  The standard library has no quantified constraint today (its one constraint is a denial), so
  nothing is typed again in the product.
- **Typed again, a constraint's goals read the stamps of the earlier typing**: the query arm reads
  its variables at the columns the load stamped (`seed_typed_query_variables`).
- **A written type naming a sort's own parameter, in a quantified constraint, is flexible**: read as
  the parameter's variable, which the goals may fix. A rule's is rigid in its body.
- **A citation relation carries no fact key**, as the drained reading did. A combinator over a
  citation (`where`, `join`, …) is typed again as written when it is drained.
- **Run-time paths no raw goal reaches now.** Each row that reached one asserts the door's refusal
  or the typed answer instead; whether the suite reaches any of them still is not measured (S4's):
  the supplier tie read as UNREDUCED (nar1x, cynpe, wi1044), WI-938's stuck state for an unground
  body-less call (wi1043), the bridge's entry check `spec_call_reads` (wi1037), the
  `OrdVerdict::SortMismatch` diagnosis (wi879), the per-answer reclassification
  `classify_unstamped_spec_op_call` (wi1044), the bridge's recorded absence of a slot no provider
  answers (gfs6a), "passed by no caller" (cbrd2), and the bridge's derivation from values with its
  sole-provider rule (dk0qj, s4d63).
- **Older gaps met rewriting the rows**, not built:
  - 9wvt7's `bareNamed`: its column leaves `T` and `E` open where `lambdaFixed`'s are fixed. The row
    asks it at a written `Result[T = Int64, E = Boom]`.
  - A set column at an interface type cannot be asked by a written type: `HashSet` answers nothing
    for a `SetLiteral` fact. wi936's `bagged` row asks the ground pattern.
  - A clause whose head column is at an interface (`streams(?x: Stream) :- listed(?x)`) and whose
    body reads it from a relation of plain values answers nothing for a typed caller (wi582).
  - The functional-relation view takes no operation a rule is written for
    (`functional_relation_arity`): `opaque("km", ?r)` of an operation only a guarded `@[simp]` law
    defines answers nothing, where `?r <=> opaque("km")` is UNREDUCED (cynpe).
  - cbrd2's `tailOfAny`: the instance the member returns is not seen at a query; the query writes
    the list's type.

**Reviewed** (/code-review high, 2026-12-06). Five findings.

- Fixed: the kept raw-query typings grew without bound. A query built afresh at each call (an
  occurrence per `KB.execute`) is never found again, and only a stored clause emptied the map. It
  is now emptied when it holds 4 096 (`TYPED_QUERY_CACHE_CAP`). Row:
  `kb::typed_query::tests::a_raw_querys_typing_is_kept_and_the_map_is_bounded`. It fails with the
  emptying backed out, and only that row.
- Fixed: a constraint the typer refused was skipped in silence at every later load, and never
  typed again. It is now typed at each load, as a rule body is, so a later load that leaves it as
  it was is refused for it too. Row: `a_later_load_is_refused_for_a_constraint_an_earlier_one_refused`
  (s35c constraint query). It fails with the refused constraint filtered out again, and no other
  row of the file does.
- Left: `kernel.not` turns a refused goal into `EvalError::Internal`, which the resolver bridge
  asserts against in a debug build. It does the same for a flounder, a fault and a cut search.
  Raising `malformed_query` instead means declaring the raise on `kernel.not`.
- Left: a goal over an entity's facts in a scope (above).
- Not a bug: `stamped_param_at`'s `NotItsHead`. A goal's stamp has the goal's own shape, after the
  loader assigned its positional arguments to declared fields and filled the omitted ones. So a
  goal whose stamp lacks a head slot cannot match the head.

**Gate** (2026-12-06, with the switches and the probe out). Before the review's fixes:
`scripts/test.sh` 13 408 passed, 0 failed, 26 ignored. After them: `scripts/test.sh` 13 410
passed, 0 failed, 26 ignored (the two review rows); `scripts/families.sh` green, no verdict moved;
`ANTHILL_TEST_TWO_STEP_LOAD=1 ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core` 12 321 passed,
0 failed, 9 ignored.

**Spec** (agreed with the user, 2026-12-06). `kernel-language.md`:

- §6.2: a quantified form is typed as one query. The condition's goals and the body's type the
  binder together, a written type is read the same way by the guard and the typer, and goals that
  leave a type open refuse the constraint at load. This replaces "a typed variable is read by the
  guard as without its type". The rows are s2's `a_constraint_guard_runs_the_goals_its_typing_gave`.
- §6.2, "Desugars to:": a quantified form desugars to no clause.
- §5.3, `KB.execute`: a query a program builds is typed as a written query is, and a refused one
  is searched for nothing. A cited relation keeps its body's typing through `project` and
  `rename`, and a relation the other combinators build is typed as written when it is drained.
- §3, labels: only an ordinary denial has a goals clause, `<label>-goals`.

## S3.5c item 5 — built (2026-12-06)

`kb.simplify` types its term (question 2 (a)), and the rewrite reads R4's types off that typing.

**What landed.**

1. **The term is typed as eval types a host's call** (`typing::host_call_env`,
   `typing::type_host_call`). That is how a file types an operation body: the call is typed in an
   operation body of `anthill.host.call`. Eval's host call and `kb.simplify` share the two. A
   requirement the typing parks as unsuppliable is a refusal there, in both
   (`UnsuppliableRequirement::into_refusal`, which the load's report uses too).
2. **A refusal is the answer.** `kb.simplify` returns `Result<TermId, QueryRefused>`, as the raw
   doors do (question 3 (a)), in a written query's words. Nothing is rewritten.
3. **The rewrite reads the typing.** The typing applies the equations a file's typing applies,
   where it proves they apply. The resolver's rewriter then runs over the typed occurrence, not
   over the term handed in. R4 reads a matched occurrence's type off its stamp (`value_type_term`
   reads `inferred_type` first), so nothing is read off the value. The resolver's phase still
   fires on the typed node in four rows (wi523's headed equation, 8j8ng's right-side variable,
   8rjk8's bound the guard fills, pw9a0's compound bound; MEASURED with a print).
4. **The answer is the typed form**, also where nothing fires: a labelled call comes back in
   parameter order (WI-20260827-1F0QP). An answer that is not the term handed in does not say a
   rewrite fired.

**Rows.** New: `wi_dapcn_s35c_simplify_typed_test` (4).

- `keep(Mk.empty(), 5)` fires to `5`, as a file's `Lib.keep(Mk.empty(), 5)` does. The typing
  reads `Mk.empty()` at its declared result, `List[T = Int64]`. Read off the value, a call has no
  list type, and the law declined.
- A requirement nothing at the call supplies is refused, as a file's body refuses the call:
  WI-945's shape at `Int64`, `Holder.twice(5)` with two providers of `Scaling` that disagree on `F`.
- A term its typing refuses is an `Err`: `keep([1], true)`, "type mismatch in keep.y (op-arg):
  expected Int64, got Bool".
- The control, `keep([1], 5)`, fires either way.

Every caller takes the `Result`: 45 calls in 12 test files, and 5 unit tests. The rows whose term a
file refuses are rewritten as taken by default 15 says:

- a law of a spec is asked at a carrier that provides it: wi582's three (`Lib` provided by `Int64`
  and `Bool`; the sibling row by `keep(x: A, y: B)` at two pairs), rule_head_bound, wi743, ak2aj,
  pw9a0;
- a law-defined operation has a body that runs it where the law declines: 8rjk8's rows, 7nbzx's;
- a carrier that does not provide the spec is refused, where the rewrite declined before: wi283's
  lacks-spec row, wi596's two, 8rjk8's requires-guard row, 7nbzx's enforced row;
- the unit tests declare their symbols (`simplify_kb`), and one row is added: an undeclared `f(42)`
  is refused, "unknown functor";
- simp_defined_call's limit row: at 61 the chain ends at `0`; at 60 the term is refused, naming the
  limit, as the load refuses the call in an operation body. It stopped one short, at
  `peel(z(k: 0))`, while the term was rewritten untyped.

A row whose subject is the resolver's rewriter itself drives it alone (`apply_eq_rules` over the
term), as a value a goal is bound to at run time reaches it: resolve.rs's two gate rows,
wi283_typer_firing's and simp_rewrite's phases-agree rows, 8dxvk's term half, mhrn1's labelled
receiver, the second half of wi582's woven row.

**Back-outs** (measured 2026-12-06; one build, a switch per mechanism, removed after). U and R over
every `kb.simplify` caller (16 modules of `wi_tests`, 165 rows, and the lib's 15); P over all of
`anthill-core`. With none, every row passes.

| | backed out | fails |
|---|---|---|
| U | `simplify` rewrites its term untyped, as before | 10 rows and 1 unit test: this item's three typed rows, wi283's lacks-spec row, wi582's woven row, wi596's two, 7nbzx's enforced row, 8rjk8's compose row, simp_defined_call's limit row; `simplify_refuses_a_term_its_typing_refuses`. The control passes |
| R | `simplify` types its term, and rewrites the term as handed in | `a_call_is_read_at_its_declared_result`, wi582's woven row |
| P | a requirement the typing parks is no refusal (`type_host_call`) | 10 rows: this item's parked row, and nine of eval's host calls (wi236, wi818, wi826, wi865, wi868, 7bjgq's two, pwk0x, s4d63) |

simp_defined_call's back-outs, measured again over its file: (7), the typer's fuel the default,
and (9), the load not keeping its limit, each fail its three rows of the limit, the `simplify` row
among them; (10), `simplify`'s own rewriter at the default, fails none. The typer rewrites the chain
at the load's limit or refuses it, so the rewriter has nothing left to stop.

**Reviewed** (/code-review high, 2026-12-06). Six findings.

- Fixed: the refusal row asserted only that the text names `keep`; it asserts the misfit now.
- Fixed: `simplify`'s doc says its answer is the typed form, and is no evidence of a rewrite.
- Not a bug: the lowering's `expect`. A law's right side cannot hold an `if` (it does not parse
  there), so the typer's splice is a term.
- Not a bug: the resolver's phase over the typed node is driven (above).
- Left: a term holding a logic variable, and the typing not kept (below).

**Gate** (2026-12-06, switches and probes out, after the review's fixes): `scripts/test.sh` 13 415
passed, 0 failed, 26 ignored; `scripts/families.sh` green, no verdict moved;
`ANTHILL_TEST_TWO_STEP_LOAD=1 ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core` 12 326 passed, 0
failed, 9 ignored.

**Found building it** (older than item 5; each holds in an operation body as at `kb.simplify`):

- **A law's labelled call pattern never matches a typed call.** The typer writes a call
  all-positional, in parameter order (WI-20260827-1F0QP). A law's pattern keeps its labels:
  `member(?x, insert(?x, s: ?s)) <=> true` does not rewrite `Bag.member(5, Bag.insert(5, s:
  ibag()))` in a body. Written positionally, `member(?x, insert(?s, ?x))`, it does. A dot call,
  `ibag().insert(5)`, is not rewritten by either. mhrn1's row drives the rewriter alone.
- **A law whose right side calls through its guard's requirement alone is refused where the typer
  fires it.** `pick[T](?x: T) <=> Tagger.code() :- Tagger[C = T, Out = Int64]`: the typer splices
  the right side as written, where `Tagger.code()` has nothing to select a provider by. A file's
  `operation outside() -> Int64 = Lib.pick(Red.red)` is refused, "no provider can be selected
  here", and so is `kb.simplify(pick(red))`. 8dxvk's row drives the rewriter alone.
- **`[]` is typed `List`, with no element type, where a call takes it at `List[T = Int64]`.** The
  stamp is the constructor's own type, and the call's instance is not written back on it. A typed
  equation that reads the element type declines: `Lib.keep([], 5)` in a body runs `Int64.keep`, and
  `kb.simplify(keep([], 5))` answers the term (MEASURED). The order of the arguments does not change
  it.
- **A rewrite's result lowered to a term loses the typer's dispatch.** `kb.simplify(double(5))` is
  `Summable.plus(5, 5)`. Run untyped (the test-only `run_with_requirements`), it is
  `OperationBodyMissing`; a host's call types it again first.

**Left.**

- ~~**A term holding a logic variable, where the typer fires a law over it.**~~ Built
  (2026-12-07): the typer matches a law one way, and `kb.simplify(g(?q, 7))` answers `?q`. The
  cause, and where else it reached, in "S3.5c item 5 — the typer matches a law one way" below.
- **`kb.simplify`'s typing is not kept**: each call types its term again (the 68 terms of the
  measurement: 49 ms beside 32 ms of rewriting). No product caller.
- **Two product paths still call the rewriter on what they hold.** The resolver's rewrite of a goal
  under `simplify: true` rewrites a clause's typed goal; a value a binding put in it is read off the
  value. How much of question 2 (a)'s "the resolver rewrites a body's goal at the types its clause's
  typing gave it" holds is not measured. Eval's `fact_monotonicity` guard rewrites a reflect call
  over a symbol, with no typed equation.

## S3.5c item 5 — the typer matches a law one way (2026-12-07)

Found building item 5, and built after it (user, 2026-12-07).

**What was wrong.** A logic variable in a call belongs to the call. The typer's firing matched a
law's left side both ways (`simp_rewrite::equation_at`, `match_view`, the resolution matcher). So a
variable of the call took what the law had at its place:

- A variable of the law, which was then left unbound. Under `g(?a, ?b) <=> ?a @[simp]`, the call
  `g(?x, 7)` bound `?x` to `?a`. The right side's `?a` was spliced as `⊥`, and the load refused the
  body at the law: "expected surface expression, got bottom / post-elaboration form".
- A constructor of the law, which the law then fired on. Under `size(nil()) <=> 0 @[simp]`, the
  call `size(?xs)` was rewritten to `0`. So `sizeByVariable([1, 2])` answered `0`, and nothing said
  so.

The resolver's rewriter matched one way already (`fire_simp_equation`, `match_view_oneway`).
`match_view_oneway`'s doc said the typer did too.

**Where a variable meets the typer's firing.**

- An operation body that writes a parameter, a `let`, `lambda` or `match` binder as `?x`. WI-487
  gives such a variable the binder's own symbol.
- An operation body's anonymous `?` written as an argument, which WI-20261020-VQPRP admits where
  a law discards it.
- A term handed to `kb.simplify`.
- Not a rule body: its variables are De Bruijn indices, which neither matcher binds.
- Not a written query: its typing fires no law. `same(?r, g(?q, 7))` under
  `same(?x, ?y) :- ?x <=> ?y` types and answers alike under both matchers (MEASURED). So does
  `same(?r, g(5, 7))`: it answers no value, where the rule body `r(?r, ?q) :- ?r <=> g(?q, 7)`
  answers `5` for `?q = 5`, the law having fired at load.

**What landed.** `equation_at` matches with `match_view_oneway`. A variable of the call is inert
there: it meets only a variable of the law, which binds to it.

**Rows.** New: `wi_dapcn_s35c_law_matched_one_way_test` (six rows, three controls).

**Back-out** (MEASURED 2026-12-07; `equation_at` matching with `match_view`, as before):

| backed out | fails | passes |
|---|---|---|
| the typer matches a law both ways | the six rows: `g(?x, 7)` with `?x` a parameter, a `let` binder or a `match` binder, each refused at load ("got bottom"); `kb.simplify(g(?q, 7))` refused; `sizeByVariable([1, 2])` is `0`; `size(?)` loads, and `sizeOfAny()` is `0` (refused as a `?` read for a value with the change) | the three controls: `g(x, 7)` and `size(xs)` with `x` and `xs` written bare, and the rule body |

**Census** (MEASURED 2026-12-07). A probe at `equation_at` matched each candidate both ways and
logged where the two disagreed, over `ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core` (passed,
0 failed), and was then removed. Eleven firings disagreed, in two files:

- nine in this change's rows (taken before the anonymous `?` row was added);
- two in `wi_vqprp_unbound_variable_read_test`: `ite(true, 4, ?)` and `firstOf(4, ?)`. The `?`
  stands where the law's right side reads nothing, so both ways fire to `4`. Only the law's
  variable at the `?` is bound one way and left unbound the other.

No stdlib body and no other row puts a variable where the two matchers disagree.

**Reviewed** (/code-review high, 2026-12-07). Four findings.

- Fixed: the lists of where a variable meets the firing left out a `lambda` binder and a body's
  anonymous `?` (in the row file, `equation_at`'s comment and above).
- Fixed: no row drove an anonymous `?` at a law's constructor. Both ways, `size(?)` loaded and
  `sizeOfAny()` was `0`. One way, it is refused as a `?` read for a value (MEASURED both ways; the
  sixth row).
- Fixed: the census and the gate were placeholders here.
- Left, older than this change: a written query's typing fires no law, where a rule body's does.
  `same(?r, g(5, 7))` answers no value, and `r(?r, 5)` answers `5`. Raised with the user.

**Gate** (2026-12-07, probe out, after the review's fixes): `scripts/test.sh` 13 424 passed, 0
failed, 26 ignored (item 5's 13 415 and this change's nine); `scripts/families.sh` green, no verdict
moved; `ANTHILL_TEST_TWO_STEP_LOAD=1 ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core` 12 335
passed, 0 failed, 9 ignored.

## A query is typed by a driver of its own (measured 2026-12-07)

Asked by the user (2026-12-07): why do a query and a rule have two implementations, if a query can
be read as a rule?

**What the language says.** A query is a rule body with no head, and gets what a rule-body goal
gets and nothing of its own (060.1 question 15, decided by the user 2026-11-27). Kernel-language
§5.3: "A query is typed where it is read, as a rule body's goal is". At run time the two are one:
the resolver runs a query's goals as it runs a body's. They differ in how they are typed.

**What the code does.** Two drivers, over shared pieces.

- A rule: `type_rule_bodies` (`typing/rules.rs`), once per stored clause. The clause's typing
  (`collect_rule_var_types`) types its variables. The dispatch walk (`dispatch_calls_in_occ`) runs
  over every goal it reads (`occ_needs_call_dispatch`): it applies the laws, dispatches dots and
  spec-operation calls, and refuses what a body may not hold. The walked body is written back
  (`set_rule_body_nodes`). Every disagreement is reported.
- A query: `route_query_goals` (`typing/rule_goal_routes.rs`). Its own typing,
  `query_goal_var_types`, reads the goals through the same `collect_occurrence_type_constraints` and
  `settle_late_positions`, and keeps only §9 item 2's refusals. The dispatch walk runs only over a
  goal that calls a spec operation owing an instance, or an operation taking dictionaries
  (`typed_spec_op_calls`). Every other goal runs as written. A quantified constraint's other goals
  are walked as well, but only for their refusals: each still runs as written.

**Why there are two.** `type_rule_bodies` is written against a stored clause. It reads the clause
by its `RuleId`, its variables are De Bruijn indices, and it writes its result into the KB. A query
is not stored. Its variables are its answers' (`Global`), it has no head, and it is also typed at
run time (`KB.execute`, a raw door, a guard). Each step that typed queries (073 §6.2, 060.1 §9,
077 S3.4, S3.5b, S3.5c) added the piece it needed to the query driver. None typed the query as a
clause.

**Measured** (2026-12-07), under `g(?a, ?b) <=> ?a @[simp]` with `g` body-less, `fact p(5)` and
`fact q(5)`:

| written | answer |
|---|---|
| rule `viaRule() :- p(g(5, 7))` | the law fires at load: one definite answer |
| query `p(g(5, 7))`, as the CLI reads it | not rewritten: one undecided answer |
| the same goal at the raw door `kb.resolve_goals` | not rewritten: one undecided answer |
| the query, with `ResolveConfig { simplify: true }` | still one undecided answer |
| `constraint qOfG: forall ?x: p(?x) -: q(g(?x, 7))` | refused at load: "not decided … `q(g(5, 7))` holds a call no implementation runs" |
| `constraint dn: false :- p(?x), not(q(g(?x, 7)))` | loads: a denial is a clause, typed as a rule |

The law is one symptom. The Left item "A written query is held to §9 alone" (S3.5c) lists others:
a goal's argument that does not fit its column, and a `===` side that does not meet the other, are
refused in a rule body and pass in a query.

**What the language keeps different.** Two things, both stated already:

- A query has no caller. A type its goals leave open is refused (§9 item 2), where a rule's head
  column takes it as a type parameter.
- An effectful call. A rule body's is refused at load (§5.3). A query's "is not run: it is
  undecided" (§5.3, the paragraph on effects).

**The option.** One clause typing, entered two ways. The query `goals`, over its variables
`?v₁ … ?vₙ`, is typed as the clause `__query(?v₁, …, ?vₙ) :- goals` with no caller, and is never
stored. It is closed over its variables, typed by the function `type_rule_bodies` runs for each
clause (taking the clause, not a `RuleId`), and opened back onto its own variables to run. "No
caller" is the one flag: a type left open at a head column is refused, not made a parameter. A
query is then held to what a rule body is held to, the laws included. A check added later is added
in one place. The quantified constraint, typed as one query, gets it too.

**Questions for the user**, as asked.

1. Type a query as a clause with no caller, through the rule's typing?
2. An effectful call in a query: refused when the query is typed, as in a rule body (a change to
   §5.3)? Or left undecided at run time, as §5.3 says now (the flag's second difference)?
3. Where it goes: S3.5c item 6 under DAPCN, or a ticket of its own? It replaces the Left item "A
   written query is held to §9 alone".

**Decided (user, 2026-12-07).**

- Question 1: "Yes, build it". S3.5c item 6, under DAPCN.
- Question 2: "let refuse them in typing". An effectful call in a query is refused when the query
  is typed, as in a rule body. §5.3's sentence changes.
- No De Bruijn form (the user: "why we need to transform variables to De Bruijn form?"). The clause
  typing keys a variable by its own id, a query's `Global` as a rule's index
  (`stamp_rule_body_var_types`). Only the dispatch walk's environment reads an index alone
  (`set_debruijn_types`), and it looks a `Global` up by its name, which every anonymous `?`
  shares. It is given the clause's types by the variable instead. The query is typed as written,
  and its answer variables are never rebuilt.
- No head (the user: "if we have no head, than any logical variable in query is unbound, right?").
  Yes: a rule's head variables are what its caller binds, and a query has no caller. Each of its
  variables is free, as a rule's body-only variable is, and is typed by its goals alone. A type
  they leave open has no caller to fill it, and is refused (§9 item 2). The `__query(…)` head
  sketched above adds nothing, and is not built.
- Except a variable a quantifier binds (the user: "except is over quantor"). The quantifier binds
  it: it ranges over the quantifier's domain, within the quantifier's scope, and is typed there
  for itself (§5.3, a scope types its own variables). So it is in a rule body, and the rule's
  typing keeps it. No caller fills it in either: its type is fixed in its scope, or refused.

## S3.5c item 6 — a query typed as a clause with no caller (planned, 2026-12-07)

**The build.** One clause typing, entered two ways: a stored rule by `type_rule_bodies`, a query
by `route_goals`. Each step below is the rule's, run for the query.

1. The typing. `finish_clause_typing` takes the clause's site (`ClauseSite`), not a rule's id and
   head. A query's goals are read as a body's (`collect_occurrence_type_constraints`), its late
   positions settled (`settle_late_positions`), its constructions judged, and what was found
   kept once each. `query_goal_var_types` stays for the typed variables' check alone, which reads
   the goals again and refuses nothing.
2. What it refuses. A query's goal is held to its relation's columns, and its `===` sides are
   compared, as a constraint's are since S3.5c: the `constraint.is_some()` gates in
   `settle_late_positions` go. Every disagreement is refused, and a contradiction.
3. The walk's environment reads a clause variable by the variable: a rule's by its index, a
   query's by its id. A query's variable is read at the type its leaf is stamped at, else at the
   type the clause's typing gives it. A typed variable is stamped in its scope, so two branches
   of `|` each read their own (WI-20261124-C6VN0).
4. The walk. Every query goal the walk reads (`occ_needs_call_dispatch`, or one holding a call
   `typed_spec_op_calls` types) is walked from the top, as a rule body's goal is. The walked goal
   is the one that runs. An effectful call is refused (§5.3, changed). The calls owing a
   dictionary are then checked on the walked goals, as now, and routed.

**What stays different**, by the language or by a measured reason:

- No caller. A type the goals leave open is refused (§9 item 2).
- The column reader. A query reads a relation's columns as the load stamped them
  (`stamped_column_type`); a rule reads them off the relation's clauses (`rule_goal_columns_at`).
  The two differ on `rule held(?o) :- ?o <=> some(3)` (wi_cbrd2, measured when it was settled).

**The spec text, proposed** (§5.3, the effects paragraph; not written yet, shown to the user).
Its last sentence today:

> A goal on such an operation that no clause writes — a query's, or one a rule builds at run time,
> `?p(?x, ?r)` over an operation passed as data — is not run: it is undecided, and the decline is
> reported as the bridge reports one (§5.3, the relational views).

Proposed in its place:

> A query is held to the same rule: it is a rule body with no head. A call in a query whose row
> holds an effect other than `Error` is refused where the query is typed. So the query
> `stamp(?x)` is refused, as the clause is. A goal no typing sees is not run. Such a goal is one a
> rule builds at run time: `?p(?x, ?r)` over an operation passed as data. It is undecided, and the
> decline is reported as the bridge reports one (§5.3, the relational views).

And in the bridge's paragraph (§5.3, the relational views), "a call that performs one is refused at
load where a clause writes it …, so what reaches the bridge is a goal no clause wrote" becomes "a
call that performs one is refused where a clause or a query writes it …, so what reaches the bridge
is a goal built at run time".

## S3.5c item 6 — built (2026-12-07)

A written query is typed as a clause with no caller, through the rule's typing, as planned in
"S3.5c item 6 — a query typed as a clause with no caller" above. A query is held to what a rule
body is held to. What it keeps of its own is that it has no caller: a type its goals leave open is
refused (§9 item 2).

**Decided (user, 2026-12-07, "Yes, all six").**

1. §5.3's text: written as proposed above. A call in a query whose row holds an effect other than
   `Error` is refused where the query is typed. A goal no typing sees — one a rule builds at run
   time — is not run, and is undecided.
2. A name that names nothing, in a query's data slot, is refused, as in a rule body (WI-1058).
   WI-863 had let a query hold one.
3. A misfit is refused where the query is read. A row whose subject is something else is
   rewritten to the spelling a rule accepts. A row whose subject was the run-time path asserts the
   refusal. The run-time paths stay, as guards.
4. A unit test that builds a goal by hand declares its functors. A goal built at run time gets no
   exemption.
5. `Set.empty()` in wi616: refused as ambiguous, as in a rule body (WI-20261205-GS9DE builds the
   answer).
6. The goal-order row of wi_cbrd2 asserts both orders. The order dependence is the rule typer's,
   filed as WI-20261207-50795.

**What the build found, beyond the plan.**

- A query reads its relation goals on a copy of its typing (`settle_late_positions`, the query
  arm). Two kinds of misfit found on the copy were dropped.
  - A field of a compound argument, found when the argument meets its column
    (`constrain_occurrence_at`), and a construction the column's instance leaves unmet. MEASURED:
    `optInt(some("s"))` over `rule optInt(?x: Option[T = Int64]) :- true` answered nothing; its
    clause twin was refused, "some.value (entity-field): expected Int64, got String". The copy's
    findings are now read (`judge_construction_instances`, `copy.found`).
  - A late position's misfit other than a column's (`settle_copied_positions` kept the
    `RuleColumn` ones alone, as before §9). MEASURED: `intList([idS("a")])` answered nothing; its
    clause twin was refused, "idS.return (op-return): expected String, got Int64". A query now
    keeps every misfit. A cycle goal's copy keeps its column misfits alone, as before.
- A query goal holding a value paired with its dictionary is walked, as the query's typing walked
  it before. A host builds such a pair too (`term_ser::decode_value`), and a call on it reads the
  pair's own dictionary where the walk types it (WI-20261129-AAGB8). MEASURED: excluded from the
  walk by analogy with a rule body's skip, seven rows of wi_aagb8 were refused, "a requirement,
  `Sp`, fixed where the call of `aagb8.Sp.size` is written". A goal riding in its citation marker,
  or holding a woven call, is still not walked (MEASURED for the marker: wi_p7vp4's negated
  citation).
- Smaller pieces, each with its MEASURED reason at its site: a type written as data in a query is
  its type value (`query_type_values_at`); a closure carried into a term built at run time stands
  at a type of its own (`visit.rs`); a goal on a bootstrap schema's relation is the resolver's
  (`rule_dispatch.rs`); a query's bracket misfit is refused once, by the clause typing (the
  `query` flag of `relation.rs` is gone); the CLI reports a contested name as the ambiguity
  (`report_refused_query`, WI-917).

**Census.** Rows whose verdict moved, before they were rewritten:

| kind | rows | rewritten to |
|---|---|---|
| an effectful call in a query | 12 | refused where read; a run-time verdict asked through a goal a rule builds at run time |
| a name that names nothing in a data slot (decision 2) | 6 | refused where read |
| a misfit (decision 3) | 23, then 9 more once the copy's findings were read | the spelling a rule accepts, or the refusal |
| a hand-built unit test's undeclared functor (decision 4) | 8 | the functors declared |
| `Set.empty()` in wi616 (decision 5) | 7 | the ambiguity refusal |
| goal order in wi_cbrd2 (decision 6) | 1 | both orders |

The run-time paths no written goal reaches now, each a guard: the mixed-carrier fault of
`builtin_arith` and its non-numeric arm (wi875), the occurs check through `unify` (wi523), a
tie's refutation (wi_5g28a), a head's bound check on a value a query hands it (wi_wf14z), the
fill of `[[]]` at a list of `Int64` (wi_yfd7f).

**Rows.** `wi_dapcn_s35c_query_typed_as_clause_test` (BACK-OUTS table at its head). Rewritten:
the rows above, each saying at its site what it asserted before.

**Back-outs**, measured over `wi_tests` and the CLI suite, one switch per mechanism:

Measured 2026-12-07, one temporary switch each, in one optimized build, then removed. With no
switch every row passes: `wi_tests` 10 671, the CLI suite 330. A switch backs out a written
query's mechanism alone unless it says so.

| back out | `wi_tests` rows red | CLI rows red |
|---|---|---|
| the walk: a goal walked only where it holds a call owing a dictionary (a constraint's goals too) | 22: item 6's three law rows and its effect row; wi917, wi_073gh, wi_4bxdw, wi_6q43w ×2, wi_76kzn ×2 (a constraint's goals), wi_9wvt7, wi_bhcvt ×2, wi_dqd5w, wi_j0rm4, wi_nx4fd, wi_qqpq2, wi_r1w5a, wi_vpewk, wi_wpvvy, wi_y6qw2 | 3: wi863's data slot, wi875 ×2 |
| the effect refusal dropped at the walk | 11: item 6's effect row; wi_6q43w, wi_9wvt7, wi_cbrd2, wi_dqd5w, wi_nfxpz, wi_nx4fd, wi_r1w5a, wi_vpewk ×2, wi_y6qw2 | none |
| a goal not held to its columns, its `===` sides not compared | 10: item 6's two rows; wi523, wi742, wi_8dxvk, wi_cbrd2 (the order row), wi_cbrd2_typed_query_variable, wi_dapcn_s3's projection row, wi_j9ssg, wi_shed7 | none |
| the contradiction not refused | 1: item 6's row | none |
| the typing refusing only what §9 item 2 refuses and a column's misfit, as before | 19: item 6's field and call rows; declared_field_type_readers, wi1096 ×2, wi523, wi936, wi_5g28a, wi_80zv8 ×2, wi_dapcn_s2, wi_dapcn_s3 ×3, wi_dy84v, wi_pw9a0, wi_wf14z, wi_yfd7f ×2 | none |
| the copy's findings not read | 12: item 6's field row; wi_5g28a, wi_80zv8 ×2, wi_dapcn_s2, wi_dapcn_s3 ×3, wi_dy84v, wi_pw9a0, wi_wf14z, wi_yfd7f | none |
| the copy keeping a column's misfit alone | 1: item 6's copied-positions row | none |
| a goal holding a value paired with its dictionary not walked | 7: wi_aagb8 | none |

Each row a switch fails fails at the verdict its mechanism gives, read off the panics: a refusal
not made ("expected a refusal, got a clean load"), the law rows' undecided answer (`(0, 1)`), the
order row's 43, wi_aagb8's call refused as left open. The CLI's three rows are the walk's: the
misfit of `add`'s operand is the walk's refusal of a call's argument, as in a rule body (wi875), and
a name that names nothing in a data slot is the walk's refusal of a name (wi863), as in a rule body.

**Reviewed** (/code-review high, 2026-12-07). Fixed: the test file's back-out table lacked the
pair walk's row; this record named `wi_tests` alone, and did not say why wi863's row is the
walk's. Left, each as it was before item 6 or as a rule's is:

- A KB with no dictionary routing (`Routing::new` answers `None`: no `find_dictionary`, as in a
  `--no-stdlib` program) types no query at all. That was so before item 6, for §9 too.
- A query's variable inside a lambda is read by its name first (`visit.rs`), so a binder of the
  same name would shadow it. Not reproduced. Reading it by its id first is not the fix: the walk's
  map holds every variable leaf of the goals, a lambda's own binder among them.
- The walk tags its refusals with their goal's file, as a rule body's walk tags an atom's
  (WI-1026).
- The CLI reports a contested name alone, and withholds the typing's other refusals: the typing
  reports that name as one that names nothing.
- A contradictory query is refused in a rule's words, naming no variable.

**Gate.** `scripts/test.sh` 13 438 / 0 / 26; `scripts/families.sh` green, no verdict moved;
`ANTHILL_TEST_TWO_STEP_LOAD=1` `anthill-core` 12 349 / 0 / 9.

**Left.**

- WI-20261207-50795: a clause's typing reads its goals in order, so `dflted(?s, ?r), carSrc(?s)`
  is refused where `carSrc(?s), dflted(?s, ?r)` answers 43.
- WI-20261207-BGPXB: a rule's column admits a construction of another sort and a tuple of another
  shape, which an operation's parameter of the same type refuses. `allBase(narrow(3))` at a `Base`
  column and `f((x: true))` at `(x: Int64)` load, in a clause and in a query alike, and the run
  answers `no solutions`. Item 6 keeps the two the same, and changes neither.

## S3.5d — measured (2026-12-07)

What S3.5d would refuse, before it is built. Measured on 662512cca with a probe kept out of the
build: `docs/measurements/060.1-section9/s35d-probe.patch`, with its runner `s35d-runs.sh` and
`s35d-census.py` (the runner's header says how to apply, run and read them).

**How.** At load, the probe writes each route that passes a typed column's parameter read nothing,
with what left it so. An operation body's citation is written at
`relation::domain_param_citation_route` (`op-…`), a rule body's goal and a query's at
`rule_goal_routes::domain_param_route` (`goal-…`). In `refuse` mode two classes are refused:

- `op-rigid`: an operation's citation fixes the column's variable at the operation's own type
  parameter, or at its sort's, and the operation holds no `SortDomain` there. Refused as an
  unprovided requirement (`CarriedMisfit::Unprovided`), naming `requires SortDomain[T = X]`.
- `goal-caller`: a rule-body goal fixes it at a variable of the calling clause, or at a compound
  over one, and the clause holds no read there. Refused as an undeclared requirement
  (`GuardRoute::Undeclared`).

One run: the full workspace under `scripts/test.sh`, refusing. HEAD passes every row, so a row that
fails is one the refusal moves. 13 264 passed, 174 failed, 26 ignored (HEAD: 13 438 / 0 / 26). No
hit is in the standard library, the examples or anthill-todo.

**The hits.**

| class | tests | files | refused |
|---|---|---|---|
| `op-rigid`, the operation's own type parameter | 111 | 22 | yes |
| `op-rigid`, its sort's parameter | 21 | 3 | yes |
| `goal-caller`, a variable of the calling clause | 63, and 3 CLI runs | 17 | yes |
| `goal-query-var`, a variable of a query | 19 | 12 | no |
| `op-ground`, a projection of an argument (`x.T`) | 3 | 1 | no |
| `op-var`, a rule-body goal's bracket | 3 | 1 | no |
| `goal-open` and `op-contradiction` | 1 | 1 | no |

**The 174 rows the refusal moves.**

1. **An operation at its own type parameter or its sort's: 125 rows in 23 files.** The plan's class
   (§9 item 5, §8.23). At the operation's own parameter 106, at its sort's 17, at both 2. They cite
   at 137 sites, 56 of them 0rrqp's `BOX` fixture under its namespaces. 0rrqp 21, p7vp4 18, s33 13,
   5g28a's rule_dictionary 9, j9ssg 9, d5wfq 8, atvc1 7, 2hx69 6, cbrd2's typed_execute 6, s35 6,
   rydnv 5, v69ps 3, and 11 files with one or two. Each is repaired by the line the refusal names.
   atvc1's `cite_pair` writes `operation viaOrd[A](x: A, y: A) -> Int64 requires WeakOrd[T = A] =
   ord(x, y).head.c`, and adds `SortDomain[T = A]` to its `requires`, as atvc1's `viaNot` already
   does since S3.5a.
2. **A rule-body goal: 46 rows, and 3 of the CLI.** Sorted by reading each row's failure and its
   fixture. On one row of each kind, the probe also wrote whether the variable is one of the
   calling clause's own stamps (`in_clause_stamps`).
   1. **Refused at HEAD already: 19 rows in 10 files.** The goal is at a variable no head column
      reaches (§8.8's case). S2 refuses it as left open, or a guard's routing refuses it
      (`` `Marker` at `keep`'s `A` ``). The probe's refusal came second, or took the place of the
      one the row names. s2 6, 8dxvk 5, cbrd2 2, and one each in 3tfwv, atvc1, p7vp4, s8cbv, and
      the CLI's kf2sd and zz7ph (`inl`).
   2. **A goal in a scope: 25 rows in 3 files.** S3.5c reads a scope on a copy of the clause's
      typing (`settle_scoped_goals`). The column types it writes there do not name the clause's
      own variables: in each of the three, the variable is in none of the clause's stamps.
      - yfd7f's `memU`, 10 rows: `(?l <=> cons(head: ?x, tail: ?)) | (?l <=> cons(head: ?, tail:
        ?t), memU(?x, ?t))`. The recursive goal is at `memU`'s own type variable. A committed
        recursion passes the clause's own read (`a_typed_recursion_on_its_own_tail_is_linear`).
      - h6323's `notGenAssoc` and `notGenMap`, 7 rows: `not(genHas(a(), "b"))` leaves `genHas`'s
        `M` open. `genAssoc`'s committed `genHas(a(), "b")` fixes it at `Assoc`.
      - s35c's `nestedNot` and `nestedAll`, 8 rows: `(tagV(?y), not(isColourW(?y))) | false`
        leaves `tagV`'s `?t` open. `?y` is the head's, and no committed goal types it.
   3. **A clause at its sort's parameter, which no column of its own carries: 2 rows.** s2's
      `a_goal_on_the_clauses_own_sort_stands_at_its_instance`: `rule bare(?n) :- held(?b), ?n <=>
      1` in `sort Box[T]`, over `rule held(?b: Self) :- stock(b: ?b)`. `Box.own`, `Box.nested` and
      `Outer.other` write the goal's bracket at the sort's parameter. And the CLI's zz7ph `prem`:
      the law `same_weight: eq(weight(?a), weight(?b)) :- related(?a, ?b)` in `sort Spec`, over
      `rule related(?a: T, ?b: T)`. This is the plan's class on a rule. §9 item 6 says where the
      requirement goes: "a `SortDomain` at a `T` that no typed column names … is written where it
      is needed".
   4. **A typed column cited at a type the caller's column leaves a bare variable: 3 rows.**
      - 5g28a's `a_free_type_variable_with_no_caller_stays_undecided`: `rule anyEl(?x) :-
        Wrap.el(?x)`. A control: with `?x` free, undecided rows only.
      - atvc1's `a_bracket_on_a_rule_body_goal_is_read`: `rule bare(?x) :- Wrap.el(?x)`. Its
        control: "the bare goal reads every instance", three answers over `src(1)`, `src("a")` and
        `src(red)`.
      - qhdgc's `the_head_parameter_spelling_already_passed`: `rule answer(?r) :- item(?x),
        inner(?x, ?r)` over `rule inner(?x: ?t, ?r)`, where `item` is a relation of facts at `Red`
        and at `Blue`. A control: `?x: ?t` is no category error.

      The caller holds no read there. An untyped column states no requirement (§8.1), and a column
      of some type (§5.3) has no type to state.

**Not refused by the probe.**

- **An operation's citation at a projection of its argument**, 3 rows in 5g28a's
  rule_head_type_variables: `operation op4(x: List, y: List) -> List[T = x.T] =
  my_rule(x).head.res`. Each call sets `x.T`, as it sets a type parameter. A requirement may be
  written at a projection (WI-20260909-S8CBV): `requires SortDomain[T = x.T]`.
- **A query's goal at a variable of the query**, 19 tests in 12 files. A query has no caller, and
  a type its goals leave open is refused (S3.5c item 6). The rows are such refusals, or queries
  that run with nothing passed, which S3.5e meets.
- **A rule-body goal's bracket, read at a variable** (`op-var`, 3 tests of s2). The bracket's
  citation is written apart from the goal's route. In `a_goals_bracket_reads_the_clauses_own_parameter`
  the goal's route passes the clause's read, and the row passes. The other two are rows of 2.1 and
  2.3.
- **wf14z's `two_clauses_of_different_sorts_are_of_some_type_for_a_rule_goal_too`**: a goal left
  open, and a contradiction. Known since S3.5b.

**Taken by default (say if one should go otherwise).**

16. **The refusal is at the caller's type parameters, and nowhere else.** For an operation: its own,
    its sort's, and a projection of its argument (`x.T`). For a rule: its sort's (2.3), and its
    declared ones. No rule in the suite cites at a declared one with nothing passed: a typed column
    or a guard always gives it a read. A variable no head column reaches stays S2's and the
    routing's, with no second refusal: 2.1's 19 rows keep theirs.
17. **The refusal names the citing operation or rule, the type, and the line to write.** An
    operation writes `requires SortDomain[T = X]`, or adds it to the `requires` it has. A rule
    writes `require SortDomain[T = T]` in its body (§9 item 6). For example: "`orderOf` cites
    `order` at its sort's `T`, and holds no `SortDomain` there: write `requires SortDomain[T = T]`
    on `orderOf`".
18. **A scope's goals are read in the clause's terms.** This is a gap of S3.5c, found here. The
    column types `settle_scoped_goals` writes name the clause's own variables, and a call's
    argument types a goal in a scope as it types a committed one. `memU`'s recursion then passes
    `memU`'s own read, and h6323's negand passes `Assoc`'s domain. Rows: the 17 of 2.2's `memU` and
    h6323.
19. **S3.5d's refusal holds in a scope too.** It is about what the caller holds, not about the
    goal. S3.5c's "nothing is refused in a scope" stays for a misfit.
20. **The rows are rewritten so.** 1's rows add the line and keep their subject. 2.3's clauses
    write the requirement, and their citations fix the parameter (`Box[T = Int64].bare(?n)`).
    zz7ph's `prem` law writes it in its premise, and is still left out of the lowering whole, its
    subject. A row whose subject was "it loads" with nothing passed asserts the refusal, and that
    its repair answers. Measurement 3 is refused, and answers 1 with the requirement.

**Questions for the user.**

6. **A typed column cited at a type nothing names.** 2.4's three clauses, and s35c's `nestedNot` and
   `nestedAll` once a scope is read in the clause's terms (18). The caller's column is a bare
   variable, or of some type, or typed only in a scope. No citation can pass anything there. Today
   the fill reads the value; S3.5e deletes that read.
   (a) **Refused at load**, as a goal over facts that fixes no type is (§8.13), and as a citation
   that leaves a parameter open is (§9 item 2). The refusal names the repair: type the caller's
   column (`rule anyEl[A](?x: A) :- Wrap[T = A].el(?x)`), or write the goal's bracket
   (`tagV[T = Int64](?y)`). 5g28a's and atvc1's controls assert the refusal. qhdgc's drops `answer`.
   s35c's two rules write the bracket, and their answers change.
   (b) **Passed the absence** (§8.20): the callee runs at every instance. A bound value is checked
   against nothing, and a free one waits for the body to bind it. The five keep their answers. But
   §5.3 says "a fill that reads an absence is refused", and here the argument holds a value of the
   type, as `ok(value: "s")` at `E` does not. That sentence would change.
   Recommended: (a). It is what was decided for a query's open type (S3.5c item 6: "its type is
   fixed in its scope, or refused").
7. **The kernel-language text**, proposed:
   - §5.3, "Each variable of a typed column's bound is a domain parameter", after "An operation
     passes what its `requires SortDomain[T = X]` holds.": "If the caller holds no `SortDomain`
     there, the citation is refused at load. The refusal names the line to write.
     `operation countAt[X]() = Wrap[T = X].el.takeN(5).length()` is refused, and
     `requires SortDomain[T = X]` is the repair. The same holds at the caller's sort's parameter,
     and at a projection of its argument (`x.T`). The requirement goes on the citing operation. A
     rule writes it in its body: `require SortDomain[T = T]`."
   - §5.3, the `countAt` sentence: "with neither, the bound keeps §2's ladder" becomes "without the
     requirement, the citation is refused at load". Its "with `?x` bound the clause reads it off
     the value's type" stays until S3.5e.
   - §8.1, *Not reached*: "a bound at the caller's own type parameter `A` is checked only where the
     caller holds `requires SortDomain[T = A]`" goes. In the paragraph's text instead: "A citation
     at the caller's own type parameter `A` needs `requires SortDomain[T = A]`. Without it, the
     citation is refused at load."

**Decided (user, 2026-12-07): question 6 (a)**, "ok, in this case (a)". Asked first: does this mean
untyped rules stop working while typed? No. An untyped rule over facts or over untyped rules passes
nothing and needs nothing. An untyped rule that cites a typed rule at a type something fixes — a
bracket, an argument of a known type, `?x <=> 1` — passes that type's domain. An untyped column
whose inferred type has an open slot is a type parameter of its rule since S2 (§8.21). What is
refused is an untyped column, or a variable of some type, handed to a typed column with nothing to
say which type: the three clauses of 2.4 in the suite, and s35c's two in a scope. What goes is one
citation that reads values of several types through a typed rule: atvc1's `bare(?x)` answered
`1`, `"a"` and `red`. One citation per type remains, as §8.13 decided for facts. Question 7 is
asked again with the build. Taken by default 16 to 20 stand.

**The build, as measured.** In this order, each step with its rows and its back-outs.

1. A scope's goals read in the clause's terms (18).
2. The refusal (16, 17, 19): at an operation's citation (`domain_param_citation_route`), and at a
   rule-body goal at its clause's sort parameter (`domain_param_route`).
3. Question 6's answer.
4. The rows rewritten (20): 1's 125, 2.3's 2, and 2.4's 3 under question 6 (a).

Each step runs the gate, the families, scaland and the load-recipe controls.

## S3.5d — built (2026-12-08)

A typed column cited at a type its citer holds no `SortDomain` at is refused at load (§9 item 5,
§8.23), as measured and planned in "S3.5d — measured" above, question 6 (a) as decided. The build
followed the measured order. Each step's rows and back-outs are below.

**1. A scope's goals are read in the clause's terms (18).** S3.5c reads a scope on a copy of the
clause's typing (`settle_scoped_goals`). Two things were missing on the copy.
- Its late positions — a call's result, a dot, a lambda — were never read (`settle_copied_positions`,
  as a query's copy reads them). `not(genHas(a(), "b"))` put `genHas`'s `M` at nothing, where the
  committed `genHas(a(), "b")` puts it at `a()`'s `Assoc`.
- Meeting a goal's columns on the copy could bind a variable of the clause to a fresh one of the
  goal's. `memU`'s recursion in its branch came out at its own copy of `?e`, and the routing,
  which knows a caller's variable only by the clause's stamps, passed it nothing.
  `in_the_clause_variables` maps each such fresh variable back to the clause's.

h6323's negands pass `Assoc`'s and `Map`'s domains, and yfd7f's `memU` passes its own read.

**2. The operation refusal (16, 17).** `relation::domain_param_citation_route` refuses
(`CarriedMisfit::UnheldDomain`) an operation's citation at its own type parameter, its sort's, or
a projection of its argument (`x.T`), where it holds no `SortDomain`. The refusal names the line:
"write `requires SortDomain[T = X]` on `op`", or "add `SortDomain[T = X]` to the `requires` of
`op`". A `const`'s citation at a type of its own is refused in its own words. A sort-level
`requires SortDomain[T = T]` satisfies an operation of the sort, as any requirement of its sort
does (measured O3).

**3. The rule refusal (16, 19, question 6 (a)).** `rule_goal_routes::domain_param_route` answers
`GuardRoute::Unheld` for a goal whose typed column is at a type its clause holds no read at. The
routing refuses it (`route_goal`) unless something else passes there: a bracket's route, a carried
route, or the clause's own recursion. A query's goal is never refused so (S3.5c item 6 refuses
what a query leaves open). Three kinds, each with its repair (`UnheldGoal`):
- **OpenColumn**: the type of a head column the clause leaves open. That is an untyped column, one
  of some type, or a column passed whole and typed only in a scope (`head_column_at_param`:
  `orEl(?x) :- Wrap.el(?x) | Wrap.el(?x)`). The repair: "write the type of `?x` in `orEl`'s head".
- **SortParam**: the clause's sort parameter, which no column of the clause carries. The repair:
  "type a column of `counted` at `T`, or cite `dom` at a closed type".
- **Unfixed**: a type nothing in the clause fixes. The repair: "write the type in the goal's
  bracket, or give the argument there a type, by a value of it or a goal the clause commits to".

**An equation is held to what a rule is held to** (the user, 2026-12-08: an equation rule has no
difference from a normal rule, "we have same SortDomain and require in condition"). An untagged
guarded `=` law is routed as a clause since WI-20261117-8J8NG, and S3.5d refuses it as it refuses a
rule. Its sides are no columns that carry a type: an equation reads a type through its condition
(WI-582). So at its sort's parameter the refusal names the repairs an equation can write: "introduce
a parameter, write it in an argument's type and require its domain, `rule size[A](?x: A) = … :-
require SortDomain[T = A], …`, or cite `dom` at a closed type". MEASURED: both load, and the
equation's bound variable alone (`rule weight(?a: T) = weight(?b) :- related(?a, ?b)`) does not, as
`require SortDomain[T = T]` at the sort's own parameter does not, for a rule or an equation. A
`@[simp]` equation's guard is not routed: the rewriter passes it nothing (S3.5e).

One fault, one refusal.
- A clause is refused once for each kind it holds no read at (`Routing::unheld_refused`).
  `dom(?y) | dom(?y)` is one fault.
- A citation of the refused clause adds nothing. `GoalColumnStamp::unheld` marks the goal, and
  `goals_passing_nothing` skips it.
- A goal the clause's typing refused already is not refused again. `mark_refused_goals` sets
  `GoalColumnStamp::refused`: §9 item 2's refusal, and a guard's routing refusal, keep theirs.

**4. Found, beyond the plan.**
- **A written requirement of another spec answered a parameter's slot.** `requires.rs`'s frame
  screen asked whether an entry covers a parameter slot's goal by its bindings alone.
  `requires_entry_covers_goal` has the spec test as a precondition, which its other callers check.
  So `requires SortDomain[T = A]` covered `b`'s `WeakOrd[T = A]` slot in `cite[A](b: Box[T =
  A])`, and the frame held no slot of `b`'s: refused, "a requirement the caller writes answers it".
  Any written requirement at the same bindings did so before S3.5d. The screen now tests the spec
  first.
- **Default 17's rule repair does not load.** `require SortDomain[T = T]` in a rule body is
  refused by the loader: "states a requirement of a type parameter the rule's head introduces, and
  this one names none". A sort-level `requires SortDomain[T]` is not handed to a clause with no
  column at the parameter (§8.1, `sort_param_slots`), as a guard at a type no head column reaches
  is not (G1). So the SortParam refusal names the two repairs that load. MEASURED: s2's four
  clauses, rewritten with a column at the sort's `T` (`bare(?n, ?b: Self)`), cited at closed types,
  answer `1` each.
- **demo2 answers.** 5g28a's `demo2_the_count_flounders` and
  `demo2_the_projected_spelling_loads_and_flounders` were pinned to flip when an answer came back.
  With the `requires SortDomain[T = X]` S3.5d asks of `countAt` and `topAt`, the clause fills `?v`
  from `Colour`'s domain. `countAt` answers `1` under each provider, and `topAt` answers
  `wrap(red)` under `ByHeat` and `wrap(blue)` under `ByName`: the rows the doc named. Renamed to
  `demo2_the_count_answers_under_each_provider` and
  `demo2_the_projected_spelling_names_its_provider`.
- **The instruments' controls have no mover.** No program path passes nothing now. MEASURED: an
  untyped load (`run_typer: false`) and a typed query against it count none either. s33's
  `a_fill_with_nothing_passed_reads_the_value` and s35's
  `an_operation_holding_no_sort_domain_passes_nothing` become the refusals of their programs. The
  counters' mover is the operation refusal backed out (below). S3.5e's plan keeps the counter as
  the control at 0.
- **s35c's two rules** type their head (`nestedNot(?y: Wrap[T = Int64])`). Question 6 (a) wrote
  "the goal's bracket"; the refusal names the head, and either loads. Each answers `wrap(1)` alone.

**5. A sort with no constructors has a domain** (proposal 077 question 9, decided 2026-11-27; for
atvc1's `Base`, the user, 2026-12-08: "Waiting type check"). S3.5d asks an operation that cites a
typed rule at its own `P` to hold `SortDomain[T = P]`, and atvc1's `Base` (`sort Base end`, whose
values are `Boom`'s and `Other`'s) had none: `viaEither[P = Base](boom("b"), 7)` was refused at the
call. Now the loader queues a domain job for a sort body that declares no constructor and no type
parameter (`load::exit_sort_with_body`), and the drain gives it the outer-type test where no
operation is declared on the sort, in its body, in a secondary entry or on a sort it requires
(`SortClass::OperationFree`): `Base.__fill(?x) :- anthill.kernel.domain(?x, Base)`, the clause an
infinite primitive's `fill` is (`fill_derive::derive_no_constructors`,
`SortDomainKind::OuterTypeTest`, was `Primitive`). It holds for `boom("b")`, refutes `lone(1)` and
waits on an unbound value (MEASURED with the builtin, before the change). Its `SortDomain` and
`Fillable` rows follow, as for every sort with a domain (S3.1). It gets no `.domain` name, as `Bool`
gets none. The stdlib's sorts it reaches: `Nothing`, `Suspension`, `External`, `Console`'s three
markers, `Time.Clock`, `anthill.cli.Main`, and `anthill.logic`'s `Minimal`, `Constructive` and
`Classical`.
- **A sort that provides a spec at itself has it too** (the user, 2026-12-08: "yes", asked whether
  such a sort should have the test in one load as it has it in two). `Handle provides
  PartialEq[T = Handle]` makes `Handle` a sort with values of its own (`SortClass::OwnValues`): an
  operation of the spec receives one. It makes none, so the sort's values are still those of the
  sorts that require it (`typing::own_values_by_a_provision_alone`: no operation in its chain,
  not opaque). MEASURED: no stdlib sort is such a sort, so the stdlib's domains do not move.
- **Not the other sorts with no constructors.** A spec (`SortClass::Dictionary`: `Time`, `Branch`)
  is checked by its value's provider, the deep test of question 9's refinement (2026-12-05), not
  built. A sort whose own operation returns or receives its value (`SortClass::OwnValues`:
  `NamedTuple`, `KB`, `Substitution`, `Filesystem`, the three stores) holds values the outer-type
  test was not measured on. A sort with a type parameter (`Set`, `KVStore`) waits for the deep test
  too. Each is declined with its reason recorded, and a citation at it is refused at load as
  before. ONE RULE decides it (`fill_derive::why_no_outer_type_test`), asked FIRST, before the
  sort's own `domain` relation or a `SortDomain` block of it is read as its domain
  (`fill_derive::declined_with_no_constructors`, from `derive_sort_domains`' first pass; review):
  a spec that wrote a `domain` would otherwise have had it as its domain.
- **A later load that declares an operation on such a sort is refused** (review). The domain was
  derived where the sort's chain declared none, and a domain once derived is not derived again, so
  `namespace q9.Base operation tick() -> Int64 = 1 end` loaded after `sort Base end` would leave a
  spec with the outer-type test. Each load's drain asks every outer-type-test sort but the
  primitives the same rule again (`fill_derive::refuse_outer_type_tests_given_an_operation`):
  "`q9.Base`'s domain is the outer-type test, derived when its chain declared no operation …
  Declare its operations in the load that declares `q9.Base`". The operation declared with the
  sort loads, and the sort then has no domain.
- **A later provision at such a sort is not refused.** `wi_szkv7` gives the abstract `Handle` an
  equality in a later load (`namespace Handle provides PartialEq[T = Handle] end`). By the one
  rule the sort still takes the test, as it takes it with the provision in its own load. MEASURED:
  the refusal's first form asked whether the class changed, and failed two of `wi_szkv7`'s rows
  (`a_discarded_layer_leaves_the_record_as_the_base_had_it`,
  `a_failed_loads_derived_rows_do_not_refuse_its_corrected_retry`).
- A typed head at such a sort now has the fill appended, as one at `Int64` has: `rule tb(?x: Base)
  :- true` asked of an unbound `?x` leaves `__domain_guard(?x, Base), domain(?x, Base)`, where it
  left the guard alone.
- Rows: `wi_dapcn_s35d_sort_with_no_constructors_test` (7): a generic operation called at `Base`,
  the fill checking a bound value and waiting on an unbound one, the fill generating nothing (as
  `Int64`'s: a count over it raises `relation_floundered`), the sorts left out refused, the later
  load's operation refused (with the operation declared together as its control), a sort providing
  a spec at itself with the test in one load, and a later provision at `Base` loading, its fill
  still checking.
- Census (the full gate, 2026-12-08): no row moved but atvc1's two `PATTERN` rows, which pass.
- Back-outs, measured 2026-12-08 over `wi_tests` (10 683 rows run), each failing these rows and no
  other. The switches are kept, applied and taken out by
  `docs/measurements/060.1-section9/s35d-base-backouts.py`, and run by `s35d-base-backouts.sh`.
  - [N] (no job for such a sort): the three rows of the domain's use, the two later-load rows and
    the one-load provision row, and atvc1's two `PATTERN` rows.
  - [C] (every class of such a sort given the test, with no later-load refusal): the
    sorts-left-out row (`Ticker`'s citation loads), the later operation's row, and q2c01's
    `a_rule_variable_typed_at_the_sort_is_refused`, whose refusal of `?x: Ticker` goes.
  - [L] (the later-load refusal answering nothing): the later operation's row.
  - [K] (the refusal's first form, any change of class): the later provision's row and
    `wi_szkv7`'s two rows; the one-load provision row; and three rows whose sorts with no
    constructors provide a spec at themselves in their own load, each refused at its load's end:
    4zrtg's `a_later_load_registers_the_proof_records_one_call_registers` (`B`), cxr5b's
    `a_constructor_less_providers_own_provision_owes_nothing_in_either_order` (`MyBag`), s8cyd's
    `a_specs_laws_are_its_own_requirements` (`X`). So the provision rule reaches those three
    fixtures' sorts too, and each row passes with it. The later operation's row fails as well:
    its refusal names another reason.
  - [P] (a sort with values of its own by a provision declined again): the one-load provision
    row, the later provision's row and `wi_szkv7`'s two rows.
- One run under [N], before the refusal was narrowed, ended with the test binary killed by SIGSEGV
  at 116 s, with no panic and no "overflowed its stack" line. The run under [N] after it, and the
  sixteen other runs of `wi_tests` measured here, did not. Its log was overwritten by the second
  run, so the row in flight is not known.
  `wi285_unrec_test::deeply_nested_else_if_types_without_host_stack_overflow` runs a minute in
  every run and was in flight at that time in the others.

**Census.** Rows whose verdict moved, before they were rewritten (the full gate, before the row
rewrites):

| kind | rows | rewritten to |
|---|---|---|
| an operation at its own type parameter or its sort's (1) | 125, in 23 files | the line the refusal names, each row keeping its subject |
| an operation at a projection of its argument | 3 | `requires SortDomain[T = x.T]` (5g28a) |
| a rule goal at its sort's parameter (2.3) | 1, and 1 CLI | s2's columns at `T`; zz7ph's `prem` cites `related` over `Int64`, at the weights (the user's choice) |
| a rule goal at an open column (2.4) and in a scope (s35c) | 3 and 8 | the refusal, and its repair answering |
| an instrument's control | 2 | the refusal of its program |
| a rule outside a parametric scope inlining one of its rules | 1 CLI | the refusal at load |
| a pinned flounder | 2 | the answers it was pinned to flip to |

**Rows.** `wi_dapcn_s35d_refused_at_load_test`: the operation refusal at each of its kinds with
its repair, the rule refusal at each kind (once, cited or not) with its repair, an equation's
refusal with its two repairs, step 1, and the frame screen's spec test. Rewritten: the rows above,
each saying at its site what it asserted before.

**Back-outs.** Measured 2026-12-07, one temporary switch each, in one optimized build, then
removed; MEASURED AGAIN 2026-12-08 on the tree with the law and `Base` decisions, `wi_tests` and
the CLI suite under every switch. With no switch, `wi_tests` ran 10 681 rows and the CLI suite
334, and failed only `wi_szkv7`'s two rows the later-load refusal's first form refused (above,
fixed since). Beyond those, each switch fails the rows it names and no other.

| | backed out | `wi_tests` rows red | CLI rows red |
|---|---|---|---|
| OP | the operation refusal (`CarriedMisfit::UnheldDomain`) | 4: this step's operation row; 0rrqp's `a_bound_at_the_callers_parameter_is_checked_through_its_domain_only`, s33's `a_citation_that_would_pass_nothing_is_refused`, s35's `an_operation_holding_no_sort_domain_is_refused` | none |
| RU | the rule refusal (`GuardRoute::Unheld` routed as no guard) | 7: this step's rule row and equation row; 5g28a_sort_domain's `a_free_type_variable_with_no_caller_is_refused`, atvc1's `a_bracket_on_a_rule_body_goal_is_read` and `a_citation_through_a_goal_that_leaves_a_parameter_free_is_refused`, s2's `a_goal_on_the_clauses_own_sort_stands_at_its_instance`, s35c's `a_scope_inside_a_branch_is_a_scope_of_its_own` | 1: zz7ph's `a_rule_of_a_parametric_scope_inlined_from_outside_it_is_refused_too` |
| DD | one refusal per fault: the dedupe per clause and kind, and a citation's `unheld` stamp | 2: this step's rule row; atvc1's `a_citation_through_a_goal_that_leaves_a_parameter_free_is_refused` | none |
| HC | a head column typed only in a scope read as open (`head_column_at_param`) | 3: this step's rule row; atvc1's same row, s35c's scope row | none |
| ST | a goal the typing refused not refused again (`GoalColumnStamp::refused`) | 4: s2's `a_base_clause_at_an_instance_leaves_the_column_open`, `a_goal_of_the_clauses_own_cycle_is_held_to_it`, `a_goal_refused_for_its_argument_is_refused_once`, `a_guarded_parameter_is_its_requirements` | 1: kf2sd's `a_clause_is_selected_by_the_frame_being_read_and_no_other` |
| SL | step 1's late positions on a scope's copy (`settle_copied_positions`) | 8: this step's step-1 row; h6323 ×7 | none |
| SR | step 1's renaming (`in_the_clause_variables`) | 11: this step's step-1 row; yfd7f ×10 | none |
| EQW | an equation's wording of the sort-parameter refusal | 1: this step's equation row | none |
| SG | the frame screen's spec test (`requires.rs`) | 4: this step's slot row; 0rrqp's `a_citation_outside_the_sort_reads_the_slot_its_argument_carries`, `a_slot_the_arguments_own_type_says_is_read`, `one_provider_or_a_named_parameter_is_read` | none |

The step-1 row was rewritten after the first runs. Its first form, a construction under the
negation and a typed head, drove neither of step 1's switches; its final form fails under SL and
under SR (above). Under OP, s33's `countUnheldAt` shape loads, raises at run, and reads one type
off a value, pinning none: the counter's mover.

**Spec** (agreed with the user, 2026-12-08: "Write it as shown"; the two sentences on a later
load, added after the review: "yes"; a provision at itself, after the review: "yes").
kernel-language §5.3: an operation's, a rule's and an equation's citation at a type its citer
holds no `SortDomain` at is refused at load, each with the line that repairs it, and a query's goal
is not refused so; the `countAt` sentence ("without the requirement, the citation is refused at
load"); a sort with no constructors and no type parameter, with no operation declared on it, in a
secondary entry or on a sort it requires, has the waiting check, a provision at itself or not; the
other sorts with no constructors have none yet; and a later load that declares an operation on it
is refused. §8.1: a citation at the caller's own type parameter `A` needs `requires SortDomain[T =
A]`. `reflect.anthill`'s `SortDomain` doc says the same of a sort with no constructors.

**Gate** (the final tree, 2026-12-08). scripts/test.sh 13 455 / 0 / 26; scripts/families.sh green,
no verdict moved; `ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p anthill-core`
12 361 / 0 / 9; scaland `testFull` green (871 tests, 2 skipped).

**Left.**

- **What reads a law over a typed relation fails on its guard**, for reasons older than S3.4
  (MEASURED 2026-12-08, the same on a build of 2026-12-02). A proof from Γ does not prove `dom(w)`
  of a parameter `w` where `dom`'s column is typed, so `size(?w) = 0 :- dom(?w)` proves no
  precondition `eq(size(w), 0)`, at a closed type too; with the guard `gt(1, 0)` it does. A
  `@[simp]` equation with such a guard does not fire: `size(?w) = 0 :- dom(?w) @[simp]` loads, and
  `size(wrap(red))` answers 5 where the guard `gt(1, 0)` gives 0. So S3.5d's equation row asserts
  that the repairs load, and runs none of them.
- **A `@[simp]` equation is not held to S3.5d.** Its guard is not routed, since the rewriter passes
  it nothing, so `size(?w) = 0 :- dom(?w) @[simp]` loads where its untagged twin is refused. A
  bracket in its guard is refused as read by no one. S3.5e's firing side.
- **The prover leaves out a law over a parameter its head introduces**:
  `rule weight[A](?a: A) = weight(?b) :- require SortDomain[T = A], related(?a, ?b)` is left out
  because "the bound of `?var_3` has no SMT sort", as `Field`'s three `[A]` laws are.
- **S2's gap**: an operation's citation of a negand over a construction, asked as a query, is
  refused by S2's walk ("given a variable of its body that nothing types"). Step 1's row says so.
- **A law's refusal is named by its subject**, `size.body`, `weight.body`, and not by its label,
  `same_weight` (S3.4's `reported_owner`).
- **The operation refusal's context names the callee's rule**: "type mismatch in tag3.rule (rule):
  … `at` cites `wi0rrqp.l2.tag3`".
- **Reviewed (/code-review high), 2026-12-08.** Fixed: the class of a sort with no constructors
  asked after its written `domain` was read; a later load's operation leaving the outer-type test
  (refused; a later provision is not, above); the spec's "no operation", narrower than the class.
  Asked after the review and decided by the user: a sort that provides a spec at itself has the
  test in one load too (above), so one program has it in one load exactly where it has it in two.
  Left: a misfit found in a scope is dropped (`rule_constraints.rs`), as S3.5c decided ("nothing
  is refused in a scope"), and the site now says so. Not this step's: the SMT builtin table panics
  on a KB with the kernel and no prelude. The review put it on the `anthill.kernel.unify` row.
  MEASURED: HEAD's table panics there too, since the kernel's `and`, `or`, `not` and the
  bootstrap's `PartialEq.eq` resolve. Filed with the user as WI-20261208-AVKJ0.

## S3.5e — measured (2026-12-09)

What S3.5e's deletions would move, before it is built. Measured on 49da67521 with a probe kept out
of the build: `docs/measurements/060.1-section9/s35e-probe.patch`, with its runner `s35e-runs.sh`
and `s35e-census.py` (the runner's header says how to apply, run and read them). The probe is
S3.5's census (`s35-probe.patch`) without its switches, and a switch for each read it deletes.

**How.** Two kinds of run. A census logs each read of a type off a value, over the full workspace
and the families, with what the citation passed at each clause opened. A deletion run takes reads
away, one switch each:

- [0] R0: a fill passed nothing faults, where it would fall back to its bound.
- [1] R1: the guard and a `domain` goal hold, and bind no variable to a type read off the value.
- [2] R2: the conformance check binds no variable to a type read off the value. A join of two
  variables stays.
- [3] R3: a derived fill's condition that nothing pinned faults.
- [4] R4: a `@[simp]` equation's typed variable, at a value with no typer's stamp, declines the
  rewrite.
- [5] R0 as the plan words it: a fill passed nothing faults only where its bound, walked through
  the clause's bindings, is still open.
- [6] R6 (below): a law used in a proof is instantiated only from a typer's stamp.
- [7] R3 as question 8 (a) reads it: the condition holds for a bound value, and binds nothing.

**A read the plan did not list: R6.** A proof from Γ takes a guarded `=` law as a premise (§5.3).
`law_type_instantiation` binds the law's type variable to the type of what its bounded variable
matched: `A` in `div[A](mul(?a, ?b: A), ?b) = ?a` is the type of what `?b` matched. A typed node
gives the typer's stamp, and any other value its own type, a literal's by its spelling. The goal a
proof runs is lowered to a term (`goal_form`), so no match carries a stamp. Each of the 7 tests
that use a law in a proof reads the type off the value. At a parameter that reads a wrong type, so
the law is not used there:

```anthill
rule mul_div: div[A](mul(?a, ?b: A), ?b) = ?a :- EuclideanDomain[T = A], Additive[T = A], neq(?b, zero)
operation risky(a: Int64, b: Int64) -> Int64 effects { Boom :- neq((a * b) / b, a) } = a
operation atLiteral(x: Int64) -> Int64 = risky(x, 2)
operation atParam(x: Int64, y: Int64) -> Int64 = if neq(y, 0) then risky(x, y) else 0
```

MEASURED: `atLiteral` owes nothing, and `atParam` owes `Boom` ("undeclared effect: Boom"). §5.3
says the law is instantiated at the type of what `?b` matches, "any other expression's as the typer
typed it". The typer typed `y` as `Int64`.

To drop `Boom` at a call, the typer proves the guard false: at `risky(x, y)` it proves
`eq(div(mul(x, y), y), x)`. The law's left side matches it with `?a = x` and `?b = y`; at
`risky(x, 2)`, with `?b = 2`. Each step, MEASURED with the probe's trace (`ANTHILL_S35E_SHOW_LAW`):

| step | at `risky(x, 2)` | at `risky(x, y)` |
|---|---|---|
| the type read for `A` | `Int64`, off the literal | `Expr`, the type of the name `y` as syntax |
| the law's requirements at `A` | passed `Int64`'s dictionaries | `EuclideanDomain[T = Expr]` has none: the law is dropped |
| the proof | holds | fails: `atParam` owes `Boom` |

The probe's `ANTHILL_S35E_LAW_INT64` gives the law `Int64` where its match carries no stamp, which
is what the typer's type of `y` would give. `atParam` still owes `Boom`. Two later steps of the law
fail at `y`, and neither is a read S3.5e deletes:

- The law's guard `neq(?b, zero)` is the goal `neq(y, zero)`. The branch knows `neq(y, 0)`. A goal
  meets a branch fact only as written, and `zero` is not `0`. The branch written `if neq(y, zero)`
  fails the same way.
- The law's typed column `?b: A` checks that `y` is an `Int64` by its value (`domain(y, Int64)`).
  In a proof `y` has no value, so the check waits, and the proof gives up. This is S3.5d's Left
  item "what reads a law over a typed relation fails on its guard".

The untyped twin `div(mul(?a, ?b), ?b) = ?a :- neq(?b, 0)` has neither step: `atParam` loads clean,
its guard met by the branch fact `neq(y, 0)`. Without the `if`, it owes `Boom`.

**The census.** The full workspace, with the probe logging: 13 455 passed, 0 failed, 26 ignored.
The families are green. 63 tests read a type off a value, in 23 files, all of `anthill-core`
(S3.5's census: 442 tests in 102 files). No family reads one, and no row of another crate.

| read | tests | what |
|---|---|---|
| R0, a fill passed nothing | 8 | the six law rows and s3's `outs`, the column's dictionary built incomplete; shed7's evidence row, none built |
| R1, a guard or a `domain` goal | 3 | 2 bind a variable no read names; 1 is a law's guard (8j8ng) |
| R2, a conformance check | 35 | a join of two variables, or a variable no read names |
| R3, a derived fill's condition | 2 | shed7's |
| R4, a `@[simp]` equation's typed variable | 14 at load, 4 at run time | at load, the typer's stamps; at run time one stamp (pw9a0), three values |
| R5, an operation's requirement read from a value | 2 | aagb8, gfs6a: proposal 073's |
| R6, a law used in a proof | 7 | each off the value |

**What each deletion moves.** `anthill-core`, optimized, on the shared base. With no switch:
12 361 passed, 0 failed, 9 ignored.

| deleted | rows red | the rows |
|---|---|---|
| [0] | 8 | the six law rows, s3's `outs`, shed7's evidence row |
| [1] | 0 | |
| [2] | 0 | |
| [3] | 2 | shed7's two rows of an unwritten argument |
| [4] | 3 | 582's `a_typed_equation_calling_through_its_requirement_rewrites_at_both_sites`, 8dxvk's `equation_rhs_uses_the_carriers_separate_dictionary`, 8j8ng's `a_variable_only_on_a_laws_right_side_is_its_conditions` |
| [0] to [4] | 13 | the sum: no row moves only under two |
| [5] | 1 | s3's `outs` |
| [5] [6] | 7 | s3's `outs` and the six law rows |
| [1] to [6] | 12 | S3.5e as planned, with R6 |
| [7] | 1 | shed7's `an_unwritten_argument_is_one_type_as_the_typer_reads_it`, at `mixed`: "`B` is a `Circle` from `x`; `y` is no `Circle`" |
| [1] [2] [4] to [7] | 11 | S3.5e with question 8 (a): the 12 less shed7's `an_unwritten_type_argument_is_read_off_the_value` (renamed `an_unwritten_type_argument_fills_a_bound_value` at the build) |

[1] to [6] over the full workspace: 13 443 passed, 12 failed, 26 ignored. The 12 are the rows
above: no row of the CLI, anthill-todo or the code generators moves. The families are green under
it. R6 is in no crate but `anthill-core`.

**The rows, by what the read gave.**

1. **A law used in a proof: 6 rows, R6.** 22s8n's `guard_rows` and `precondition_rows`; v0rpw's
   `euclid_div_is_used_at_a_euclidean_domain_and_not_at_a_zero_divisor` and
   `the_field_laws_are_used_at_a_field`; 8j8ng's `a_laws_goal_is_passed_the_laws_instances`; cbrd2's
   `a_laws_guard_reads_the_dictionary_its_guard_read`. No citation passes the law anything. The
   instantiation fixes `A` off the literal (`2`, `2n`), and the fill then reads its bound, ground:
   R0 under [0], not under [5]. Under [6] `A` stays open, the fill faults, and the guard is not
   refuted: "undeclared effect: Boom".
2. **A guard's variable that its provision fixes: s3's `outs`, 1 row.** `rule outs[A](?x: A, ?o:
   List[T = ?e]) :- Tagger[C = A, Out = ?e], ?o <=> []`, asked `outs(it(n: 1), ?o)`. The query
   passes `IT`'s domain for `A`, and nothing for `?e`. The guard does not bind `?e`: its dictionary
   was passed, and nothing reads its `Out`. The fill reads `List[T = ?e]` with `?e` open, and `[]`
   is in it at every `?e`. No type is read off the value, but the bound is open: R0 under [5]. The
   same goal in a rule body, `rule viaRule(?o) :- outs(it(n: 1), ?o)`, loads, and the query
   `viaRule(?o)` is refused (MEASURED): "the type of `viaRule`'s column `_1` is left open at this
   goal: it is `List[T = ?e]`, and nothing fixes its `T`". S3.5's census put `outs` in kind 1,
   "refused at load by S3.5d"; a query's goal is not refused so.
3. **An unwritten type argument: shed7's 2 rows, R3.** `entity holder(p: Pair2[A = Int64])` leaves
   `B` unwritten. `Holder`'s derived fill checks `p` at `Pair2[A = Int64, B = ?]`, and the
   condition pins `B` off the first value it types. No citation can pass `B`: `Holder` has no
   parameter for it. The probe also writes, at the derivation, each field whose type leaves an
   argument of a sort with a domain unwritten. Over the full workspace and its standard library
   there are two: shed7's `Holder`s, at `Pair2` and at `Duo`.
4. **A rewrite of a value no typing reached: 3 rows, R4.** 582's and 8dxvk's rows drive the
   resolver's rewriter alone on a raw term (`kb.apply_eq_rules`). 8j8ng's rewrites `pick(3)`
   through `kb.simplify`, typed, under `pick(?x) <=> w(?y: ?t) :- src(?y) @[simp]`: `?y` is the
   guard's witness, the fact's `5`, and `?t` is read off it. The law's own typing fixed `?t` at
   `Int64` at load.
5. **shed7's evidence row** moves under [0] alone. [0]'s fault takes the place of the row's ("not a
   dictionary or a type"). Under [5] the bound `7` is ground, and the row's fault is raised.
6. **R1 and R2 move nothing.** Their pins bind a variable no read names, or join two variables.

So the plan's "after S3.5a–d nothing reaches it" is false at 1 to 4.

**The plan, revised.** S3.5e builds:

- R0: a fill passed nothing reads its bound as the clause fixed it, and faults, naming the column,
  where the bound is still open ([5]).
- R1 and R2: no variable is bound to a type read off a value (taken by default 10). No row moves.
- R6: the proof passes the law the type the typer gave the operand, carried with the goal it
  proves. The six rows answer as before. `atParam` still owes `Boom`: at `y` the law's `A` is
  `Int64` and no longer `Expr`, and the law then fails on its guard (the two steps above).
- R4: the rewriter reads the typer's stamp, and on a raw term it declines. 582's and 8dxvk's rows
  drive it alone; they are rewritten to assert the decline, beside the typed rewrite they assert
  already. A variable only on the right side reads the type its law's typing fixed: 8j8ng's row
  answers as before.
- R3 and s3's `outs`: questions 8 and 9.

**Taken by default (say if one should go otherwise).**

21. **R6 is S3.5e's.** It reads at load, in the typer's own proof, but it is the same read: a type
    off a value, where the typer had typed the operand. The proof is given the typer's types.
22. **A raw term is not rewritten by a typed equation.** `kb.apply_eq_rules` on a term no typing
    reached declines it, as `kb.simplify` refuses a term its typing refuses. Question 2 (a) said a
    rewrite reads the typing's types; a raw term has none.
23. **The two counters go.** `domain_value_reads_by_this_thread` and
    `domain_value_pins_by_this_thread` count the reads S3.5e deletes. Nothing increments them after
    it, so they are no control. The rows that assert 0 keep their answers' asserts.

**Questions for the user.**

8. **A field whose type leaves a type argument unwritten** (shed7's 2 rows).

   ```anthill
   sort Pair2
     sort A = ?
     sort B = ?
     entity pr(a: A, b: B)
   end
   sort Holder
     entity holder(p: Pair2[A = Int64])
   end
   rule ok(?h: Holder) :- true
   rule okOne(1) :- ok(holder(p: pr(a: 1, b: 2)))
   ```

   Today `okOne` answers 1: the check of `p` reads `B` off `2`.
   (a) **Checked at some type there.** The field's written part is checked, and `B` at some type in
   each position, binding nothing, as a wildcard part is (taken by default 9). `okOne` answers 1.
   A value whose two `B` positions disagree passes: `duo(a: 1, x: circle(r: 1), y: square(s: 2))`
   is accepted as a `Duo[A = Int64]`. The typer refuses it in an operation body ("expected Circle,
   got Square").
   (b) **A fault where such a value is checked** (the plan as written). `okOne` raises at run time,
   naming the field.
   (c) **`Holder` has no domain**, as a sort with a field of a function type has none
   (`field_fillable`). The derivation declines it, naming the field. A typed column at `Holder`
   checks only that the value is a `Holder` (§5.3, "a sort whose domain is declined"). `okOne`
   answers 1, and `holder(p: pr(a: "s", b: 2))` passes too.

   A refusal at load is no option of its own: a citation at a type parameter fixed at a declined
   sort passes the type itself, and the fill only checks that the value conforms (§5.3), so a
   refusal would hold `rule ok(?h: Holder)` and not `Wrap[T = Holder].el(?x)`.
   Recommended: (a). An open type in a derived condition is a wildcard part, as one the citation
   leaves open already is (taken by default 9), and it costs only the tie: the two `B` positions
   are not held to one type. The census finds no other such field.
9. **A guard's variable that its provision fixes** (s3's `outs`, item 2 above).
   (a) **The citation fixes it through the provision.** Where a citation fixes `A`, `A`'s provision
   of `Tagger` gives `Out`, and the citation passes that type's domain for `?e`, here `Int64`'s.
   An operation's `requires` clause already fixes its other parameters so (WI-20260829-70XVH).
   `outs(it(n: 1), ?o)` and `viaRule(?o)` answer `[]`.
   (b) **Refused at load**, as `viaRule(?o)` is today: nothing fixes `?o`'s element type. The
   query writes it to answer.
   (c) **A fault when the fill runs** (the plan as written).
   Recommended: (a). The program says what `?e` is, and an operation's citation already reads it
   so. (b) refuses a program whose types are all fixed.

**Decided (user, 2026-12-09): question 8 (a), "Any type there"; question 9 (a), "Fixed by
provision".** Taken by default 21 to 23: asked to be explained first.

Explained (2026-12-09), and asked: build S3.5e with the three defaults as they are, or also fix the
two later steps of the law at `y`, so that `atParam` owes no `Boom`? **The user: "Also fix
atParam".**

## S3.5e — built (2026-12-09)

No type is read off a value (060.1 §9). S3.5e builds the plan as revised above, with questions 8 (a)
and 9 (a) as decided, the defaults 21 to 23 as taken, and the two later steps of the law at a
parameter (the user's "Also fix atParam"). `docs/measurements/060.1-section9/s35e-lawparam.anthill`
now loads clean. Each part's rows and back-outs are below.

**1. The reads deleted.**
- **R0.** A typed column's fill with no dictionary passed reads its bound as the clause fixed it.
  Where a variable of the bound is still open, the goal is a fault (`lower_apply_domain`):
  "apply_domain: the type of a typed column is open where its value `5` is filled: no citation
  passed it, and nothing in the clause fixed it". A type that is more than the variable is named
  there: "the type `List[T = ?t]` of a typed column …" (the review's fix). No program the loader
  admits reaches it. A query that writes the goal does: `apply_domain(?d, 5, ?t, ?b)` is undecided,
  on that fault. Before S3.5e it read `Int64` off `5`, and held.
- **R1 and R2** (taken by default 10). The `domain` builtin and the typed head's conformance check
  answer at some instance of the bound's variables. They keep only the joins of a bound's variable
  with the value's own open one (`type_variable_joins`), and bind none to a type. Two columns of one
  head are tied by the type their citation passed (S3.5a): `same([1, 2], ["a"])` over `same[T](?a:
  T, ?b: T)` is refused where it is typed, and `same([?h], [red()])` answers `red` and `green`.
  A written `domain` goal binds nothing: `domain([1, 2], List[T = ?t]), domain(["a"], List[T =
  ?t])` holds.
- **R3** (question 8 (a)). A derived condition at a type nothing pinned holds for a bound value, and
  binds nothing. An unbound value waits.
- **R4** (question 2 (a), taken by default 22). The rewriter binds a typed equation's bound at the
  type the typer stamped on the redex's part. A value no typing reached binds none, and the equation
  is not applied to it. A variable only the right side writes reads the type its law's own typing
  fixed. The rule typer records it on the clause (`record_fixed_bound_types`,
  `RuleEntry::fixed_bound_types`). 8j8ng's `pick(?x) <=> w(?y: ?t) :- src(?y)` reads `?t` as
  `Int64`, by `src`'s column, where it read it off the guard's witness.
- **R6** (taken by default 21). A law a proof uses is instantiated at the type the typer gave what
  its typed variable matched (`law_type_instantiation`). A place with no such type instantiates
  nothing, and the law is not used there.
- **The counters go** (taken by default 23): `domain_value_reads_by_this_thread`,
  `domain_value_pins_by_this_thread`. The rows that asserted 0 keep their answers' asserts.

**2. The goal a proof asks carries the typer's types** (what R6 reads).
- An argument's place takes the type the typer gave the argument at the call
  (`carry_argument_stamps`): `y` of `risky(x, y)` is at `Int64`.
- Each place takes the fixed type of its twin in the conjunct the goal was built from
  (`carry_determined_types`, called in `effects::clause_goal`).
- The conjunct the signature typed takes the fixed types of the copy it was typed on
  (`type_conjunct_comparisons`). Found: a literal the contract writes, `neq((a * 2) / 2, a)`,
  lost the law without it, since the stored conjunct carried no type at `2`.
- Found: wi567's three rows failed. An argument's stamp let the goal's instance pairing pair a name
  the caller binds with its sort's dictionary (`Instance[Dictionary[impl = List], xs]`), and the
  goal then met no Γ fact written over `xs`. A name the caller binds is held out of the pairing by
  its term (`is_a_name_the_caller_binds`, `pack_calls_under`'s `unpaired`).
- Found: 8j8ng's `a_laws_goal_is_passed_the_laws_instances` faulted under R0, at `nz`'s column. A
  law's own `SortDomain` reads are bound at the type its variable was instantiated at, the
  dictionary a citation passes there (`law_type_instantiation`). The law's guard `nz(?b)` over
  `nz[A](?b: A)` then passes `Int64`'s domain.

**3. "Also fix atParam"** (user, 2026-12-09). Two steps of the law failed at `y` (measured above).
- The guard `neq(?b, zero)` at `Int64` is woven through `Int64`'s dictionaries, and the branch knows
  `neq(y, 0)`. A proof meets Γ at the goal's closed values where it meets nothing as written
  (`gamma_candidates_at_values`, `goal_at_its_closed_values`). A woven call at closed types is read
  as the plain call. Each argument holding a call over no parameter is evaluated: `zero` is `0`. A
  closed call's value is what the goal says there, and evaluating it binds nothing.
- The typed column `?b: A` checks `domain(y, Int64)`. A parameter is at the type the typer gave it
  for every value it stands for. So a type test whose operand the typer typed at a type with no
  variable HOLDS where that type conforms to the bound (`domain_holds_by_the_operands_type`).
  Before, a parameter as the operand left it undecided, and where the type does not conform it
  still does: a value of a sort that refines the type may stand for the parameter (the review,
  below).

`atParam` owes nothing now. The controls owe `Boom`: no `if` (`bare`), a branch on another fact
(`otherFact`, `if neq(y, 1)`), the divisor `0` under the branch (`atZero`). The same holds through a
law's guard that cites a typed relation (`nz`), and at a generic operation
(`riskyG[T](a: T, b: T) requires EuclideanDomain[T = T], PartialEq[T = T]`, MEASURED with the CLI:
`riskyG(x, 2)` and `riskyG(x, y)` under the branch owe nothing, without it `Boom`).

**4. A guard's element is what the carrier's provision says** (question 9 (a);
`meet_guard_elements`). A goal's columns are at what its callee's guards say there. Where the goal
fixes a guard's carrier at a concrete type, the type's provision of the spec says each other
parameter (`spec_instance_at_receiver`, the reading an operation's call makes of its `requires`,
WI-20260829-70XVH). Each typed column is met with it. The meet runs where a goal is committed, again
once the clause's other positions are read (a carrier fixed later: `viaLate`), on a query's copy,
and on a cycle's. In a scope, what does not meet is dropped, as S3.5c decided.
- `outs(it(n: 1), ?o)` puts `?o` at `List[T = Int64]` and passes `Int64`'s domain. `viaRule`,
  `viaLate` and the query answer `[]`.
- What does not meet is the column's misfit, as an operation's call refuses its argument.
  `toN(m(v: 3), 5, ?r)` is "type mismatch in toN._2 (rule-column): expected String, got Int64".
  MEASURED: `toNop[X, U](x: X, u: U) -> Int64 requires Conv[A = X, B = U]`, called `toNop(m(v: 3),
  5)`, is "type mismatch in toNop.u (op-arg): expected String, got Int64". Before S3.5e the routing
  refused the goal: "no provider answers `Conv[A = Meters, B = Int64]`". A carrier written at two
  parameters gets one refusal at each column at it, as the call does at each argument:
  `same(m(v: 3), m(v: 4))` under `Conv[A = X, B = X]` and `sameOp(m(v: 3), m(v: 4))` both report
  "expected String, got Meters" twice.
- One fault, one refusal: the routing does not refuse a rule's goal the typing refused, for a
  guard no provider builds at its types (`GoalColumnStamp::refused`, found by its span,
  `mark_refused_goals`). A query's goal was marked so too, by identity; that mark failed no row
  and was taken out (RQ, in the back-out table).
- Where the carrier's provisions disagree on a parameter, the reading says nothing
  (`agreed_by_every_provision`), and the routing decides as before: prva2's
  `an_element_inside_a_column_type_selects_the_instance` answers `8` and `7`.

**Rows that moved**, each rewritten as decided and saying at its site what it asserted before:
- 582's `a_typed_equation_calling_through_its_requirement_rewrites_at_both_sites` and 8dxvk's
  `equation_rhs_uses_the_carriers_separate_dictionary` (R4): the raw term, and 8dxvk's occurrence no
  typing reached, decline; the occurrence with the typer's stamp fires and runs.
- shed7's `an_unwritten_argument_is_one_type_as_the_typer_reads_it`, renamed
  `an_unwritten_argument_is_any_type_there` (question 8 (a)): `mixed` answers `1`.
- s2's `a_guards_element_parameter_is_its_requirements` (question 9 (a)): `go2` answers `7` on the
  condition that `?u` is a `String`; `go3`'s `5` is refused at its column.
- prva2's four (question 9 (a), found by the suite): `a_call_no_provision_binds_is_refused`,
  `a_conversion_row_is_no_instance` and `a_structural_binding_admits_no_carrier` are refused at the
  column; `a_goal_at_the_callers_two_parameter_guard_passes_its_dictionary`'s `meters` at each of
  its two columns. The routing's own controls no longer move these rows, since the typing refuses
  first. The routing's refusal at concrete types is still driven by `goMixed`
  (`a_variable_binds_its_parameters_alike`).
- The counters' rows (s33, s35, s35c, s35d): the counts go, and the answers stay.
- shed7's `an_unwritten_type_argument_is_read_off_the_value`, renamed
  `an_unwritten_type_argument_fills_a_bound_value` (question 8 (a)): it answered as before, and
  its name and doc said the type was read off the value.
- Rows older than S3.5e that a mechanism of it now keeps passing say so at their site, as
  measured: s3's `a_guards_and_an_equations_bound_variables_are_quantified` (MG), 8j8ng's
  `a_variable_only_on_a_laws_right_side_is_its_conditions` (FB) and
  `a_laws_goal_is_passed_the_laws_instances` (LP), wi567's three discharges (UN).

**Rows.** `wi_dapcn_s35e_no_type_off_a_value_test` (8): question 9 (a) (`outs`: a carrier the goal,
a later bind and a later goal's column fix; `["a"]` and `viaP` refused once in a rule, and `["a"]`
once in a query); R0's fault, with the type given as its control, and at a type with an open
variable, named; a written `domain` goal binding no type (R1); a law at a literal and at a parameter
under its branch, with three controls; a law's guard through a typed relation; a literal the
contract writes; a generic callee's law at the caller's types (AS).

**Back-outs** (MEASURED 2026-12-09; `ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core --test
wi_tests` under one switch at a time, `docs/measurements/060.1-section9/s35e-backouts.py`, run by
`s35e-backouts.sh`). With no switch: 10 689 passed, 0 failed. Each switch fails the rows named and
no other:

| switch | backed out | rows that fail |
|---|---|---|
| R0 | the fill passed nothing reads its bound off the value | s35e's `a_fill_passed_nothing_at_an_open_type_faults`, `a_fill_at_a_type_with_an_open_variable_names_it` |
| R1 | the `domain` builtin binds the bound's variables | s35e's `a_domain_goal_binds_no_type_off_its_value` |
| R2 | the typed-head check binds them, into σ | none: the check meets a bound with a variable a pin binds through no door. A query's own `?t` is a placeholder (S3.5c), which no pin binds, and a rule's citation at an open type is refused at load (S3.5d) |
| R3 | a condition at a type nothing pinned reads it off the value | shed7's `an_unwritten_argument_is_any_type_there` |
| Q8 | that condition answers nothing, and waits | shed7's `an_unwritten_argument_is_any_type_there`, `an_unwritten_type_argument_fills_a_bound_value` |
| R4 | the rewriter binds off a value no typing stamped | 582's `a_typed_equation_calling_through_its_requirement_rewrites_at_both_sites`, 8dxvk's `equation_rhs_uses_the_carriers_separate_dictionary` |
| R6 | a law's type read off its match | none: every place of a proof's goal that meets a law is stamped (AS, CD, OT), and the read gives a stamped place its stamp |
| FB | the types a law's own typing fixed, read by the rewriter | 8j8ng's `a_variable_only_on_a_laws_right_side_is_its_conditions` |
| LP | a law's `SortDomain` reads, at its instantiated type | 8j8ng's `a_laws_goal_is_passed_the_laws_instances`; s35e's `a_laws_guard_passes_its_typed_relation_the_laws_type` |
| AS | an argument's place takes the call's type | s35e's `a_generic_callees_law_is_at_the_callers_types` |
| CD | a proof's goal takes the conjunct's fixed types | s35e's `a_literal_the_contract_writes_is_at_its_typed_type` |
| OT | the conjunct keeps the copy's fixed types | the same row |
| UN | a name the caller binds is held out of the pairing | wi567's `then_branch_not_is_empty_discharges`, `else_branch_is_empty_discharges`, `a_discharged_call_still_evaluates` |
| GC | Γ met at the goal's closed values | s35e's `a_law_a_proof_uses_is_at_the_typers_types`, `a_laws_guard_passes_its_typed_relation_the_laws_type` |
| TD | a type test that holds by its operand's type | the same two |
| MG | the guard's elements met | s2's `a_guards_element_parameter_is_its_requirements`; s35e's `a_guards_element_is_what_the_carriers_provision_says`; s3's `a_guards_and_an_equations_bound_variables_are_quantified`; prva2's `a_call_no_provision_binds_is_refused`, `a_conversion_row_is_no_instance`, `a_goal_at_the_callers_two_parameter_guard_passes_its_dictionary`, `a_structural_binding_admits_no_carrier` |
| ML | the meet after the walk | s35e's `a_guards_element_is_what_the_carriers_provision_says` (`viaLate2`, a carrier a later goal's column fixes) |
| UB | the routing's refusal held back for a goal the typing refused | s2's `a_guards_element_parameter_is_its_requirements`; prva2's `a_call_no_provision_binds_is_refused`, `a_conversion_row_is_no_instance`, `a_goal_at_the_callers_two_parameter_guard_passes_its_dictionary`, `a_structural_binding_admits_no_carrier` |

A mark on a query's goal the meet refused (RQ), so that the routing would not refuse it again,
failed no row, with a row that refuses such a query (`outs(it(n: 1), ["a"])`, once): it was
taken out. With no switch the second pass ran 10 691 rows (the two new ones), 0 failed.

Two runs of the first pass ended in a SIGSEGV, under R1 (at 64 s) and AS (at 119 s), and neither
reproduced on a rerun; S3.5d recorded one such too. The table's rows for R1 and AS are the reruns'.

**Left.**
- **A branch that writes the guard's member by its name** still owes `Boom`: `if neq(y, zero) then
  risky(x, y)` (MEASURED 2026-12-09). A proof reads the goal's closed calls by their values, and
  Γ's fact keeps `zero` as written, so `neq(y, 0)` meets no fact. Reading Γ's facts at their
  closed values too would meet it.
- **A call over a parameter is met as written**: `goal_at_its_closed_values` evaluates no argument
  naming a parameter or an eigenvariable of the proof, since the bridge has no instance to pass it.
- **A misfit the meet finds in a scope is dropped**, as S3.5c decided ("nothing is refused in a
  scope"), and the site says so.
- **Two provisions of one spec at one carrier that disagree on an element** fix nothing by the
  meet, and the routing refuses the goal, "`Tagger[C = IT, Out = ?goal_instance]` is not decided
  by the goal's types", even where the goal's column fixes the element: `rule viaStr(?o: List[T
  = String]) :- outs(it(n: 1), ?o)` under `provides Tagger[C = IT, Out = Int64]` and `provides
  Tagger[C = IT, Out = String]` (MEASURED 2026-12-09, with the CLI; the second provision is
  refused too, its member `tag` returning `Int64`). The routing's (S3.3); the spec says nothing of
  this case.
- **R0's fault is reached by a query, and by a written `apply_domain` goal**, and by no clause
  the loader admits. A query's goal at a typed column whose type nothing fixes is not refused
  (S3.5d), and its fill faults: `gen2(?x)` over `rule gen2(?x: ?t) :- ?x <=> ?x` gives one
  answer, conditional on the residual `apply_domain` goal, with the warning "apply_domain: the
  type of a typed column is open where its value `?_` is filled: no citation passed it, and
  nothing in the clause fixed it", and the search is marked incomplete (MEASURED 2026-12-09,
  found by the review). Before S3.5e the goal waited for the value, and the type was then read
  off it. `gen2(5)` holds: the query types `5` at `Int64` and passes that type's domain.

**Gate** (2026-12-09, after the review's fixes and RQ's removal): `scripts/test.sh` 13 463 / 0 /
26 (S3.5d's 13 455 and this step's eight rows); `scripts/families.sh` green, no verdict moved;
`ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 scripts/test.sh -p anthill-core` 12 369 / 0 / 9
(the recipe observed TWO-STEP); scaland `testFull` green (871, 2 skipped).

**Reviewed** (/code-review high, 2026-12-09), four findings, all fixed:
- (important) the gate that let a proof decide a type test over a parameter decided it BOTH ways
  at the parameter's type. A value of a sort that refines it may stand for the parameter, so a
  refutation there is unsound: under `not`, `Boom :- domain(s, Other)` over `s: Base` (with
  `sort Other requires Base`) would have been discharged for a caller passing `other(n: 1)`.
  The gate now clears the test only where the type holds (`domain_holds_by_the_operands_type`);
  elsewhere the test stays undecided, as before S3.5e. MEASURED after the fix: both callers of
  that program owe `Boom`, and `atParam` still loads clean.
- (nit) R0's fault printed the open type as `?_`; it names the type only where the type is not a
  bare variable.
- (nit) the comment over R0's fault, and the entry above, said no program reaches it; a query
  does (the entry above).
- (nit) the Γ consult cloned the frame's substitution on every candidate selection.

**Spec — agreed with the user (2026-12-09, "Apply as shown")**, over a preview that showed each item's
text in place, now and proposed (`docs/kernel-language.md` §5.3 and §8.1). Items (A)–(G) as drafted
here, with four corrections made while placing them, and (H):
- (A) §5.3, a bound that is a type variable (line ~3319). Drop "and with `?x` bound the clause
  reads it off the value's type". Add: "The clause never reads the type off the value. A query's
  goal is not refused so. If no citation passed the column's dictionary, and a variable of its
  type is still open when the value is filled, the goal is a fault that names the type: the
  query `gen2(?x)` over `rule gen2(?x: ?t) :- ?x <=> ?x`."
- (B) §5.3, the plain-relational `domain(?x, T)` goal (line ~3103). "SUSPENDS where the
  variable is still unbound or either side is a type VARIABLE" becomes: it suspends where the
  variable is still unbound. "A bound with a type variable in it is decided at some instance of
  the variable, and the goal does not bind it: `domain([1, 2], List[T = ?t])` holds and leaves
  `?t` open, so `domain(["a"], List[T = ?t])` holds after it."
- (C) guard elements (after line ~2945). "If a citation fixes the carrier, the carrier's
  provision gives each element the guard leaves open. With `provides Tagger[C = IT, Out =
  Int64]` on `IT`, `rule outs[A](?x: A, ?o: List[T = ?e]) :- Tagger[C = A, Out = ?e], ?o <=> []`
  cited as `outs(it(n: 1), ?o)` has `?o` at `List[T = Int64]`. If the goal puts that column at
  another type, the goal is refused at the column, as an operation's argument is:
  `outs(it(n: 1), ["a"])` is refused, "expected List[T = Int64], got List[T = String]"."
- (D) a condition's fill (after line ~3225). "A condition at a type nothing fixes holds for a
  bound value, at some type, and binds nothing. Such a type is a parameter a field's type leaves
  unwritten: `B` in `entity holder(p: Pair2[A = Int64])`. No citation can pass it, since the
  sort has no parameter for it. So two positions at it are not held to one type: `duo(a: 1, x:
  circle(…), y: square(…))` is in `Duo[A = Int64]`'s domain, though the typer refuses that
  value in an operation body. An unbound value at such a type waits: nothing enumerates an
  unknown type."
- (E) a law used as a lemma (line ~3611). "`A` is the type of what its bounded variable `?b`
  matches — a literal's by its spelling (§2.4), any other expression's as the typer typed it"
  becomes "`A` is the type the typer gave what `?b` matches: a literal, a call, or a parameter
  of the operation". After "`risky(x, 0)` is refused", add: "A parameter is at its type for
  every value it stands for. So under a branch that knows `neq(y, 0)`, `risky(x, y)` is proved
  too: `if neq(y, 0) then risky(x, y) else 0`." MEASURED with the `requires` form and the
  `effects` form alike.
- (F) typed patterns on equations (after line ~3742). "The guard reads the type the typer gave
  the matched value, never a type read off the value. A bound with a variable in it binds the
  variable at that type. If the law's own typing fixed the variable, it is at that type: in
  `pick(?x) <=> w(?y: ?t) :- src(?y)`, `?t` is the type of `src`'s column. A value no typing
  reached carries no type: a raw term handed to the rewriter, or a value a goal is bound to at
  run time. Such a value binds no variable of a bound, so the equation does not fire on it. A
  bound with no variable in it checks any value, as before."
- (G) what the rule engine's "unifies" is (lines ~6647, ~6650). "opened per activation and
  pinned by the value" becomes "opened per activation and fixed at the citation". "`my_rule([1,
  2], ["a"])` has no solution: the first column fixes `?t`, and the second is checked against
  it" becomes "`my_rule([1, 2], ["a"])` is refused where it is typed: the first column fixes
  `?t` at `Int64`, and the second puts it at `String`" (MEASURED earlier in S3.5e, `same`).
- Corrections made while placing the text. (A): the fault prints no type where the type is a bare
  variable, as in `gen2`, so the text says the fault reports that the column's type is open. (D): the
  example is one program, the row's `Holder` and `Duo` (the draft mixed in a `Pair2`). (E): the two
  new sentences close the paragraph. Right after "`risky(x, 0)` is refused" they would change what
  the next sentence ("So are the relations a law's guard calls…") refers to. (F): "as before" is
  dropped, and a value no typing reached "has no type the typer gave it", since a literal still
  has its own.
- (H) §5.3, `?x: Summable` (the user, reading the paragraph, 2026-12-09: "it should not be true,
  we will be able to use Summable in rules"). The load error stays, as the implementation has it,
  and the paragraph now says it holds the place: "**Not yet:** a spec as the type of a rule's
  variable. Until its meaning there is designed, writing one is this load error, so that no program
  depends on a reading chosen by accident." WI-20261006-8DXVK had closed the question as "decided
  for now and not yet designed". The sentence before it, that a spec is no type of its providers'
  values (WI-20261005-KSSA4, user 2026-10-05), is kept. No ticket tracks the design.
