# 077 S2 — rule members in a provision's `where` block: the plan and its questions

Status: draft, 2026-12-02; its one open question decided 2026-12-03 (WI-20261127-V69PS). The analysis for proposal 077's S2; the proposal is
amended with the decisions once they are taken. S1's record: `docs/measurements/077-section8/`.

## What exists today (cited from the code, 2026-12-02, on cc818a4bd)

- **Grammar.** `provides_members` (tree-sitter `grammar.js:1078`) admits `operation_declaration`
  only. The Rust converter flattens a block into the carrier's operations, each marked with its
  provision (`convert_provides_clause_items`, `parse/convert.rs:6333`); Scala does the same
  (`AnthillParser.scala:3013`, `flattenProvisionMembers`).
- **A block's operation** is the carrier's own operation (`Carrier.op`), recorded as a
  `ProvisionMemberInfo` fact (`emit_provision_member`, `load.rs:54638`). Operations are dispatched
  through `SortOpsTable.by_impl`: impl sort → SHORT name → operation.
- **A rule's head** introduces its name where the name ladder finds nothing (kernel-language §8.6),
  so `rule r` in `sort S` is `S.r`; a clause is stored under its scope's owner.
- **The domain** is a per-sort table (`SortDomainEntry`, `kb/fill_derive.rs`): a derived relation
  `<Sort>.__fill`, one clause per constructor, each reading the whole dictionary once and filling a
  field through `apply_domain(__domain_sub(?self, k), ?f)`. The resolver replaces `apply_domain` in
  place with the provider's fill (`lower_apply_domain`, `resolve.rs:9604`). A written domain is a
  1-ary `domain(?x)` in the sort, unparameterised only.
- **A spec member goal in a rule body** is woven into a dispatch through a declared requirement's
  dictionary for OPERATIONS only (`collect_covered_calls`); a rule member goal such as
  `SortDomain[T = Colour].fill(?x)` is refused today (`refuse_unread_brackets`).

## The plan

**S2a — parsing.** `rule_declaration` admitted in `provides_members` (tree-sitter), a block's
rules kept on the clause in the Rust IR (`Item::ProvisionRules`) and in Scala's, not flattened into
the carrier (which would make them `S.fill`, against §2). Rows: corpus cases; a parser-parity file
both parsers read. No answer moves.

**S2b — the block is an anonymous sort; a written `SortDomain` block answers through today's
table.** The block opens a scope of its own under the carrier, with a name no program can spell. A
new table `rule_members: (provider, spec member) → relation` (S1: keyed by member, not short name).
A written `SortDomain` block replaces the derivation for its carrier: the table's entry is
"Written", with the block's conditions; the block's clauses are lowered to today's derived shape
(one read of the whole dictionary; a member goal at condition `k` becomes `apply_domain(__domain_sub
(?self, k), x)`), so the resolver needs no change yet. Rows, each driven: a `Colour` block writing
`red` and `green` — a typed column answers 2, `countAt[X = Colour]()` answers 2 (3 without the
block); a `Nat` block with `fill(s(p: ?p)) :- fill(?p)` answers `z`, `s(z)`, … in order; a carrier's
own `rule fill(?x) :- ?x <=> 7` beside the block answers 7 alone, the column still 2; `Box` written as
a block answers 4 / 2 / 3 at `Colour` / `One` / `Box[T = One]`; each refusal, by its message.

**S2c — the derivation files its members; dispatch generalised.** Every derived and primitive
domain is filed in `rule_members` too (the relation keeps its name `<Sort>.__fill`). A builtin
`apply_member(D, member, args…)`, lowered in place in the resolver from the dictionary's provider
and the member; `apply_domain` becomes its `Fillable.fill` case, keeping type evidence, tuples and
generation by size, with a debug check that the two tables agree. The typer weaves a rule member goal
covered by a declared requirement into it. Rows: a spec `Pick` with `rule pick(?x)` and two witnesses
with blocks — `picks[A](?x: A) :- Pick[T = A], Pick.pick(?x)` answers each witness's values; `Box`'s
element through the derived `Colour` member still 4 / 2 / 3.

Gate at each: the workspace, the families, scaland, and the two load-recipe controls (the new table
crosses the sealed load and `deep_clone`).

## Taken by default (each follows from 077 as decided; say if one should go otherwise)

1. **Where a block's rules live.** The name is the block's; the clause is stored under the carrier
   as a block operation is (066), so the readers that take a clause's domain to be a sort keep
   working.
2. **A block's rule with no body** is a declaration, as in a sort (077 open question 1).
3. **A member a block leaves unimplemented** is refused, as a provision missing an operation is: a
   `SortDomain` block with no `fill` is refused.
4. **A written block replaces the derivation** (077 §1). A written 1-ary `domain` rule beside it is
   refused (one domain per carrier, §5.1). A block on a sort with no constructors waits for S4.
5. **A `SortDomain` block on a witness sort** is refused (077 open question 5). The existing one-line
   witnesses (the je2mt / cxr5b rows) stay as they are until S3/S4 rewrite them.
6. **The derived relation keeps its name** `<Sort>.__fill` until S4.
7. **A rule member goal outside a block**, at a concrete type (`SortDomain[T = Colour].fill(?x)`),
   stays refused in S2; S3 opens it with the lookup by head.
8. **Scala** parses a block's rules and carries them in its IR; its loader does not load provision
   blocks today, and does not start in S2.
9. **`Box`'s row** (S4's in 077 §8) is S2b's: the block form is what makes it writable.
10. **How a block's clause reads its provision**: one read of the whole dictionary, today's derived
    shape, so S4 moves nothing.

## Decided

**How a rule head in a block resolves — DECIDED (user, 2026-12-03): always the block's own.** 077 §2 says a provision's rules are "exactly" a sort's
rules, and that the block "takes no name in the providing sort". In a sort, a head goes through the
name ladder: if an enclosing scope already defines the name, the clause is added to that relation
(kernel-language §8.6). In a block that would go wrong twice. A carrier's own `rule fill` would
receive the block's `fill` clauses. And a namespace that imports `Fillable.fill` would make the block's
clauses clauses of the spec's declaration.

- **Taken:** a head in a block always names the block's own rule. A helper rule in the block
  (§9's `checkCase`) is the block's too. The one difference from a sort is that a block's clause
  never adds to a relation outside the block. Bodies resolve names as in a sort.
- Not taken: the ordinary ladder, with the carrier's members and the spec's member skipped.
