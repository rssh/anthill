## Attributes

- id: WI-20261225-273QN-072-a-fact-of-an-entity-write
- created: 2026-12-25T08:20:38Z

- status: Open
- status_agent: user
- status_at: 2026-12-25T08:20:38Z

- acceptance: cargo-test

## Description

072, A FACT OF AN ENTITY — write the part of proposal 072 (constructor contracts, `requires` / `ensures` on an entity declaration) that holds every clause supplying an entity's values to the entity's `requires`, so an invalid fact is unrepresentable; the loader's records (`SortInfo`, `OperationInfo`, `ProvisionMemberInfo`, …) are entities, and their normal form becomes their `requires`. Filed with the user 2026-12-25 ("Let write a ticket for entity facts and move work on modifying (adding part) existing proposal here. Write summary of questions and discussion in ticket"). The work is the proposal text, discussed with the user before it is written; the implementation is 072's own ticket, WI-20261017-WPBXQ.

HOW IT CAME UP. WI-20261221-0H36M's last two sites read the loader's records and meet a malformed row: `kb/load.rs` `check_contract_clause_goals` (an operation with a declaration site and no readable `OperationInfo`: its `requires` / `ensures` names go unchecked) and `kb/typing/requires.rs` `provision_member_of_uncached` (a `ProvisionMemberInfo` row with an unreadable field: skipped). A program can write these records — of the loader's family (`SortInfo`, `OperationInfo`, `FieldInfo`, `EntityInfo`, `SortRequiresInfo`, `SortGoalInfo`, `SortProvidesInfo`, `ProvidesConditionInfo`, `ProvisionMemberInfo`, `MemberInfo`, `DescriptionInfo`, `DeclarationMeta`, each a namespace-level entity of `anthill.reflect`) only `SortProvidesInfo`, `SortRequiresInfo` and `SortGoalInfo` are refused (`refuse_if_head_is_a_loader_record`). MEASURED 2026-12-25 (the debug CLI):

  fact ProvisionMemberInfo(operation: 42, provided: 7)                    debug panics at requires.rs:1291; release skips the row
  fact ProvisionMemberInfo(operation: Leaf.describe, provided: Other)     loads, well-formed and false; no visible change in the program tried
  fact ProvisionMemberInfo(Leaf.describe, Other)                          skipped silently (by position, WI-20261225-4AJ2B)
  fact OperationInfo(name: chk), or by position                           no effect: chk's bogus `requires` name is still refused; load.rs's site not reached
  fact SortInfo(name: 42)                                                 refused by the field's type, "expected Symbol, got Int64"
  fact SortInfo(name: Leaf, kind: sort, definition: Leaf, constructors: [], operations: [], parameters: [], requires: [])   a second, false record of Leaf loads; go() still 7

THE USER'S MODEL, in the user's words (2026-12-25): "the issue that in SortProviderInfo we have some modified (or normalized) representation, when we have non-normalized representation, we should throw, I think this can be fixed by entity conditions (which are in proposal) and after this we will be enable setting of all entities with conditions"; "fact is rule p(x) :- true. From such point of view, requires in facts are just conditions"; "entities without requirement conditions should not be created at all. So, invalid facts - are unrepresentable"; on `SortInfo` being an entity, "then it should be required"; "maybe this will be additional chapter to existing proposal about entity requirements (need to look on size)"; and, choosing (A) below, "the invocation (i.e. what you name - goals) should be checked like operations with proof. But 'prove the condition from its body' is about right part".

DECIDED WITH THE USER 2026-12-25 ("yes"):

1. THE LEFT PART. A clause whose head is an entity with a `requires` supplies values of it, and the `requires` is proven from the clause's right part, its goals; a clause it is not proven of is refused at load. A fact is the clause `p(x) :- true`, so its condition must hold of the values written in it. Of three readings weighed for a rule — (A) refused unless its goals prove the condition, (B) the condition added to its goals as a guard, so an invalid value is silently never produced, (C) each value checked when the rule fires, failing loudly — the user chose (A).
2. THE RIGHT PART. A goal that builds a value of the entity — its constructor invoked, as the argument in `holds(positive(n: ?x))` — is checked as an operation call with a precondition is: proven from what the goals before it establish, else refused. This replaces 072 §2's "an undetermined precondition floats" for a clause; nothing floats.
3. A goal that only READS the entity as a relation (`positive(n: ?x)`, matching values that exist) builds none and owes no proof; the clause assumes the condition after it, as 072 §2's "what was required is kept" says.
4. So no value built while a query runs is invalid — every clause that can build one was proven at load — which closes the path 072 §5 leaves open (a term built by unification during resolution).
5. The loader's records are entities: their normal form is written as their `requires`, a program's record and the loader's are held to the same conditions, those conditions replace the three refusals, and every entity is writable by a program. Then the two 0H36M readers never meet a malformed row.

SIZE: 072 is about 1 190 words (body about 1 020, acceptance about 110); a part of 400–600 words keeps it under the ~2 000 a proposal is held to (CLAUDE.md), placed as "§4. A fact of an entity" before "What does not change", with an acceptance row per point. If it grows past that, it is 072.1.

OPEN QUESTIONS, for the part to answer:

a. Form, not truth. A record in normal form that states something false — the `ProvisionMemberInfo` above, a block membership the source does not have — is a declaration by reference (as `fact DefaultProvider(spec: …, provider: …)` declares a default) or is checked against the declarations by its condition.
b. Field types are part of the normal form: `ProvisionMemberInfo`'s fields are `Term`, so `operation: 42` passes the fact's type check, where `SortInfo.name: Symbol` refuses it. With WI-20261225-1H9JM (the reflect interface review).
c. What a proof from the goals can use (the logical environment of proposal 050, as an operation body's precondition is proved, WI-539), and what it costs: a rule the typer cannot prove is refused, so measure the library and the corpus.
d. A fact with variables — `fact Pair2(a: ?x, b: 2)` loads, and holds for every `a` (MEASURED: `Pair2(a: 7, b: ?b)` answers `?b = 2`) — must satisfy the condition at every value of them.
e. A fact of a functor declared nowhere (`fact undeclared(1, 2)` loads, MEASURED) has no entity and no conditions: outside this part, noted.
f. A fact written by position of an `anthill.reflect` entity is stored as written (WI-20261225-4AJ2B): the conditions read both spellings as one fact, so that bug is fixed first or with it.

MEASURED 2026-12-25 besides: a rule may have an entity as its head — `rule Pair2(a: ?x, b: 5) :- Pair2(a: ?x, b: 2)` beside `fact Pair2(a: 1, b: 2)` answers `Pair2(a: 1, b: 5)`.

THE WORK: the part drafted and shown to the user before it is written into docs/proposals/072-constructor-contracts.md (the language, not its implementation; CLAUDE.md); 072's acceptance rows for it added to WI-20261017-WPBXQ. TIED: WI-20261221-0H36M (the two sites above), WI-20261017-WPBXQ, WI-20261225-1H9JM, WI-20261225-4AJ2B.

ACCEPTANCE: the part agreed with the user and written into 072, under ~2 000 words in all; WPBXQ's acceptance carries its rows. Documentation only.

## Changes

### 2026-12-25T08:38:33Z — feedback — user

2026-12-25, measured while writing WI-20261221-0H36M's last batch, and the user's decision on it ("yes"). OPEN QUESTION (a), FORM NOT TRUTH, HAS A CONSEQUENCE: the typer reads the FIRST OperationInfo fact of an operation (op_info::build_op_signatures), so a program's written before the declaration replaced the loader's. Beside fact OperationInfo(name: chk, return_type: String), operation chk() -> Int64 = "not a number" loaded and go() -> String = chk() answered "not a number"; a fact naming only chk left chk's requires unchecked. The forged record is in normal form, so no check of a record's form refuses it; a condition that admits such a record has to be checked against the declaration, or the record refused. Until this part says how, a program's own clause stored as a fact of OperationInfo or ProvisionMemberInfo is refused at load as the other three loader records are (kernel-language §5.1, refuse_if_head_is_a_loader_record), and the two readers' leftover cases are panics in every build. When the conditions land, that refusal is to be replaced by them.

