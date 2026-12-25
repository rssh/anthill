## Attributes

- id: WI-20261225-1H9JM-review-the-reflect-interface-a
- created: 2026-12-25T07:07:55Z

- status: Open
- status_agent: user
- status_at: 2026-12-25T07:07:55Z

- acceptance: cargo-test

## Description

REVIEW THE REFLECT INTERFACE A PROGRAM READS AND BUILDS ITS OWN SYNTAX THROUGH — `NodeOccurrence`, `enum Expr` and the readers and builders between them — before the macro tickets are filed on it. Decided with the user 2026-12-25 ("Looks, like all reflect interface need to be reviewed"; "file ticket for review of reflect interface and than will create tickets for macro implementation, depends (or tied with) macro interface"). Found deciding WI-20261221-0H36M's last macro site (`kb/simp_rewrite.rs` `try_expand_macro`, a macro whose result is no node), where the question "may a macro return an `Expr`?" turned out to have no answer the interface supports.

THE SURFACE (stdlib/anthill/reflect/reflect.anthill): the sort `NodeOccurrence`; `enum Expr` and the entities its forms hold (`MatchBranch`, `ApplyArg`, `type_arg`, `enum Pattern`); and the operations on a node — `occurrence_term`, `occurrence_span`, `occurrence_owner`, `sub_occurrences`, `sub_occurrence_labels`, `occurrence_type`, `operation_body`, `reject`, `make_apply` — with the classifier that makes an operation a compile-time macro (`typing::is_macro`, proposal 043.1 §3.1).

WHAT IS WRONG WITH IT, as found 2026-12-25:

1. A node and its shape have no way between them. `NodeOccurrence` is a node (its shape, position, type, owner, origin); an `Expr` is the shape of ONE node, whose children are nodes (`if_expr(cond: NodeOccurrence, then_branch: NodeOccurrence, else_branch: NodeOccurrence)`, mirroring the Rust `Expr` of `kb/node_occurrence.rs`). 043.1 §3.3 planned the pair — `occurrence_expr(occ) -> Expr` to read a node's shape, `make_occurrence(e: Expr, from: NodeOccurrence) -> NodeOccurrence` to build one — and neither exists (no match for either name in the code or the stdlib). A program reads a node only as its children with no form (`sub_occurrences`), their labels, its metadata, or a stored term (`occurrence_term`, which is `⊥` for an `if`, a `let`, a `lambda` or a `match`); it builds only a call (`make_apply`).

2. 043.1 §3.1 treats the two as one: "every parameter is an occurrence (`NodeOccurrence` / reflect `Expr`) and so is the result", and `is_macro` counts `Expr` as an occurrence type, while §3.3 says a macro returns a `NodeOccurrence`. A parameter typed `Expr` is handed a node. MEASURED 2026-12-25 (the debug CLI), `pick` below with the body and types in the table:

     namespace macro.m1
       import anthill.prelude.{Int64, Bool}
       import anthill.reflect.{NodeOccurrence, Expr}
       import anthill.reflect.Expr.{int_lit}
       operation pick(x: NodeOccurrence) -> Expr = int_lit(value: 7)
       operation trigger(x: Int64) -> Int64 = x
       rule trigger(?x) <=> pick(?x) @[simp]
       operation consumer() -> Int64 = trigger(5)
     end

     pick                                                    debug                   release (the assertion off)
     (x: NodeOccurrence) -> NodeOccurrence = x               consumer() = 5          the same
     (e: Expr) -> Expr = e                                   5                       the same
     (x: NodeOccurrence) -> Expr = int_lit(value: 7)         panics, simp_rewrite.rs:2000   "type mismatch in pick.x: expected NodeOccurrence, got Int64"
     (e: Expr) -> Expr = int_lit(value: 7)                   panics                  "expected Expr, got Int64"
     -> Expr = if_expr(cond: bool_lit(value: true), …)       refused: "type mismatch in if_expr.cond: expected NodeOccurrence, got Expr"

   With a temporary build splicing the returned value through the existing `node_occurrence::value_as_occurrence` (restored by hash): `int_lit(value: 7)` gave 7, `if_expr` over the arguments 5, and an `if_expr` whose child is a `lambda` argument was refused at 1:1, "expected surface expression, got bottom" — that function reaches a form through a stored term, so each child is copied, and a child with no term form is lost.

3. One vocabulary, two meanings. The same `Expr` entity names are a node's shape (children nodes) and the stored-term encoding a node is printed and materialized as (`occurrence_term`, `materialize_from_handle`; children terms, or `⊥`).

4. Fields of terms left from before proposal 022: `ho_apply(predicate: Term, args: List[Term], …)`, `ho_apply_within`, `type_arg.value: Term`, `var_pattern.type_ann: Term`, beside node children everywhere else.

5. What a program writes and what the typer emits share one enum: `apply_within`, `constructor_within`, `lambda_within`, `ho_apply_within` (a call after requirement insertion, its dictionaries in `requirements: List[NodeOccurrence]`), `requirement_at_sort`, and `requirement_at_current`, marked obsolete and "kept so older IR snapshots still parse", stand beside `if_expr` and `apply`.

History: until 2026-03-22 `Expr`'s children were `Expr` (a data tree; operation bodies were terms of it); proposal 022 (be077763b, 2026-03-22) made them `ExprOccurrence`; WI-252 (5bf42b929, 2026-05-24) merged `ExprOccurrence` and `Occurrence` into `NodeOccurrence`; 043.1 was written over that interface (0dc833c48, 2026-07-15).

THE WORK: for each sort, entity and operation of the surface above — what it is for, who produces it and who reads it (the loader, the typer, the evaluator, persistence, a program) — and the target interface, as a revision of proposal 043.1 or a new numbered part (a proposal describes the language, under ~2,000 words; `CLAUDE.md`), discussed with the user before it is written. A starting point to discuss, not decided: a node is a `NodeOccurrence` and its shape an `Expr`; the reader and the builder are real; a macro takes and returns nodes; the stored-term encoding and the typer's own forms are kept apart from the forms a program writes. Then the macro-implementation tickets, filed with the user, depending on this one. No code changes here.

TIED: WI-20261221-0H36M's site `kb/simp_rewrite.rs:2000` (`try_expand_macro`'s arm for a macro result that is no node: a debug assertion, and a release build keeps the call and reports its argument's type) waits on the macro tickets this gives; WI-20261223-DAVAZ (a macro's splice of an over-arity constructor read as data) is in the same area.

ACCEPTANCE: the design agreed with the user and written; the follow-up tickets filed with the user. Documentation only; the suite is unchanged.

## Changes

### 2026-12-25T07:16:46Z — feedback — user

2026-12-25, with the user: the TIED site kb/simp_rewrite.rs:2000 is now its own ticket, WI-20261225-FAX95 (Open, a bug), depending on this one; when the macro-implementation tickets are filed it gets an edge to them too.

### 2026-12-25T09:24:41Z — feedback — user

2026-12-25, found by /code-review on WI-20261221-0H36M's last batch: KB.assert's refusals reach a program as a host panic. KB.assert is declared operation assert(kb: KB, term: Term, sort: Type) -> Option[T = StoredRef[T = Term]], with no error channel, and the generated bridge (anthill-stl reflect/bridge.rs, fn assert) does kb.assert_checked_persistent(...).unwrap_or_else(|e| panic!("KB.assert: {e}")). So every refusal of the run-time write door (KnowledgeBase::check_fact_mutation_target) aborts the interpreter instead of raising: a row of another arity (wi_6wvjb), a row beside a bodied rule, and since that batch a row of one of the loader's records (SortProvidesInfo, OperationInfo, ProvisionMemberInfo, ...). None means 'a registered constraint rejected the fact', so it is no channel for a refusal either. For the review: KB.assert's contract — an Error in its row, or a result that says why — and the bridge's other panics on a refused read (KB.stored_facts_of).

