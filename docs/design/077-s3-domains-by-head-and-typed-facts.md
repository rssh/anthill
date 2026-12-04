# 077 S3 with 060.1 §9 S3–S4 — the plan and its questions

Status: drawn 2026-12-03 (WI-20261127-V69PS, WI-20261127-DAPCN), against the code on 56e9873fc,
the rows below measured there. Its three questions decided by the user the same day (below), and
written into 060.1 §8.13, §8.24 and §8.25. S2's plan: `docs/design/077-s2-rule-members.md`.
S3.1 built the same day: what landed, what it measured and where it left the plan are in
"S3.1 — built", at the end. S3.2 built the same day: "S3.2 — built", after it. S3.3 built
2026-12-04: "S3.3 — built", last; its kernel-language text agreed with the user and written the
same day (§5.3). Next: S3.4.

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
