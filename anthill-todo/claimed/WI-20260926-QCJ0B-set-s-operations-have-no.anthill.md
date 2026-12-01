## Attributes

- id: WI-20260926-QCJ0B-set-s-operations-have-no
- created: 2026-09-26T09:50:55Z

- status: Claimed
- status_agent: claude
- status_at: 2026-11-30T15:40:56Z

- acceptance: cargo-test

- tags: proposal-068

## Description

`Set`'S OPERATIONS HAVE NO IMPLEMENTATION, SO A COMPARISON OVER THEM IS DECIDED BY SPELLING — `intersection({1,2}, {2}) = {2}` answers false definitely, and `not(...)` over it proves a falsehood.

MEASURED (068's problem section, `main` at fa32695e; sets written as `insert`/`empty` chains; (total, definite)):
  insert(insert(empty(),1),2) = insert(insert(empty(),2),1)   (1, 1)   truth 1
  intersection({1,2}, {2}) = {2}                              (0, 0)   truth 1
  not(intersection({1,2}, {2}) = {2})                         (1, 1)   truth 0 — NAF proves a falsehood
  union({1}, {2}) = {1, 2}                                    (0, 0)   truth 1

WHY. `Set.empty` / `insert` / `union` / `intersection` / `difference` have no body, no host mapping and no provider. `Set`'s equality works by rules that match UNEVALUATED `insert` / `empty` terms in their heads — symbolic algebra, which `reduce_operand` deliberately never dispatches (WI-1057; `is_unreduced_op_call`'s doc). `union` / `intersection` / `difference` have no rule that normalizes them, so a comparison over one falls to the structural compare and answers false. An abstract spec without an implementation is legitimate (068 §2.3, user) — the defect is the DEFINITE verdict.

AFTER 068 STEP A2 (WI-20260926-K4JGC) every comparison over an unquoted `Set` application is UNREDUCED — undecided — including the `insert`/`empty` ones that answer correctly today: the five `wi616_semantic_eq_test` rows WI-1057 measured.

DECIDE WITH THE USER — the library route (068 §2.3):
 (a) an IMPLEMENTATION, so `Set`'s operations run;
 (b) keep the algebra SYMBOLIC and QUOTE it (068 §1.3): its rules match quoted terms, `rule contains(↑insert(?, ?y), ?x)`, which needs WI-189's `↑` bracket and WI-190's holes;
 (c) both — an implementation for values, the quoted algebra for reasoning about terms.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): the four rows above answer their truth column — or UNDECIDED, never false, where the route leaves an operation unimplemented; after A2 the five wi616 rows answer their truth or undecided, stated per row. CONTROLS: `SortedSet`'s rows unchanged; `Set`'s `eq` / `contains` / `subset` rules' own tests restated for the chosen route.

## Changes

### 2026-09-30T04:03:39Z — feedback — user

ROWS FROM WI-20260926-K4JGC (user, 2026-09-30). (1) THE POPULATION IS WIDER THAN wi616's FIVE: after K4JGC, 18 rows assert UNDECIDED over the insert/empty algebra and are this ticket's acceptance to restore — wi616_semantic_eq_test (Set section, 4 rows + larger_set), wi625_eval_semantic_eq_test (6 eval-side rows: PartialEq.eq/neq and Set.eq over insert chains, refused loudly 'could not be decided'), wi625_sld_eval_bridge_test::typed_op_body_eq_over_set_evaluates_via_bridge (a TYPED op body's eq over Set), wi939_contains_rename_test (set_contains / set_equality — the contains rename's composition row), wi880_reflect_mapping_test::a_nested_host_call_reduces (its algebra guard) and wi_vpewk_host_op_operand_test::symbolic_algebra_at_an_operand_is_still_left_as_data. (2) PRE-EXISTING, measured on main at dc576716 before K4JGC: a rule-body set LITERAL never reaches Set.eq's insert-headed rules — rule l1(1) :- {1, 2} = {2, 1} answers NO solutions (a definite refutation; not(...) over it would prove a falsehood), while kernel-language §8.3 says eq({1,2}, {2,1}) holds. SetLiteral stays a reflect SetLiteral term (convert.rs BuildFrame::SetLiteral), not an insert chain. Whichever route this ticket takes must cover the literal too.

### 2026-10-23T09:22:22Z — feedback — claude

FROM WI-20261017-CK7PP (2026-10-23, d1633320): Set.empty() in an operation body is now refused at load (a member naming its sort in its result alone, nothing providing Set with a member); Set.contains / insert on an argument typed Set still load, by the user's decision — the value's sort answers when the call runs. The SET LITERAL {1, 2} in an operation body is left to this ticket: it types as Set[T = …] and makes a Set with no carrier (MEASURED: Set.contains({1, 2}, 1) loads and dies 'operation has no body: Set.contains'); kernel-language says the literal is 'desugared by typing to concrete constructors', and with no provider there are none. Whichever route this ticket takes decides what the literal builds.

### 2026-11-16T10:13:07Z — feedback — claude

Measured 2026-11-16 on 7c63d768 (found in WI-20261105-CBRD2 part 5g): set literals are compared as written, not as sets. rule eqSets() :- {1, 2} = {2, 1} answers no solutions in a rule body, where rule eqSame() :- {1, 2} = {1, 2} holds; and requires eq(s, {1, 2}) at needy({2, 1}) is refused as an unsatisfied precondition.

### 2026-11-29T16:19:47Z — feedback — user

2026-11-29 (proposal 068 rewritten with the user on WI-20261128-XFD17): §2.3's second route changes. A head is data (§1.3), so keeping Set's algebra symbolic needs no quote, no ↑ bracket and no WI-190 holes: its rules are laws about its operations, written as they are now, rule contains(insert(?, ?y), ?x). The comparisons over Set's operations stay UNREDUCED, and the route this ticket takes is unchanged.

### 2026-11-30T15:36:55Z — feedback — user

ROUTE DECIDED WITH THE USER 2026-11-30 (068 §2.3), replacing (a)/(b)/(c). (1) `Set` has NO IMPLEMENTATION OF ITS OWN: it is a spec its providers implement. set.anthill loses its relational `eq` / `subset` / `contains` rules and its bodyless own `eq` behind `provides PartialEq/Eq[T = Self]`; each provider supplies its equality. The `<=>` laws stay, laws about the spec's operations (068 §1.3). (2) Every operation but `empty` takes the set as its FIRST ARGUMENT and is dispatched on it: `Set.insert(x, y)` inserts into `x`, and `x`'s provider runs it. (3) `empty` STAYS `operation empty() -> Self`, the identity each provider supplies (proposal 039, 'Not a const: abstract algebraic identities': an identity that differs by carrier is a nullary operation, not a `const`). The laws over `empty()` stay as written, read at the carrier of the law's redex. Written alone, `Set.empty()` names no carrier and is REFUSED AT LOAD, in a rule body too and in both spellings. (4) The ordered provider is `SortedSet`; the hashed one is a new `HashSet` (requires `Hash[T]`; over the `Map` arena, no new host code, suggested, not decided). Open: whether `SortedSet` provides `Set` only where its `O` is an `Ord` (under a coarse `WeakOrd` its `union` is not commutative, sortedset.anthill); it needs `subset` / `intersection` / `difference`. (5) The SET LITERAL `{…}` at `Set[T = X]` is desugared by typing through a LADDER: `HashSet` where `X` provides `Hash`, else `SortedSet` where `X` provides `Ord`, else a LOAD ERROR naming `X` and both specs, with the repair (give `X` one, or name a provider). NO list-backed fallback (user: inefficient). `Set[T = X]` as a TYPE stays legal for an `X` with `Eq` alone. (6) The SECOND ARGUMENT of `union` / `intersection` / `difference` / `subset` / `eq` is ANY `Set`, as the spec writes it, and `Set` gains an element walk so a provider can read a set of another provider (`union` and a mixed `eq` cannot be written without one).

MEASURED 2026-11-30 on 0441d9975 (CLI; a scratch list-backed provider `LSet` of `Set`). (a) The four rows above and two facts' `insert` chains compared: undecided (residual), none definite. (b) STILL LIVE: `{1, 2} = {2, 1}` in a rule body answers no solutions, and `not({1, 2} = {2, 1})` holds, NAF proving a falsehood. (c) `Set.contains(<an LSet value>, 1)` answers NO SOLUTIONS, a definite false: `Set`'s own `contains` rules take the call and it never reaches the provider (`LSet.contains` of the same value answers true). (1) removes the capture. (d) `Set.insert(<an LSet value>, 2)` in a rule body is undecided, warning 'a value at `anthill.prelude.Set` that is no instance reached a call of `anthill.prelude.Set.insert` ... no load paired it with its sort's dictionary': a rule body does not pair a provider's value at a `Set` place (073 §2). (e) `Set.insert(LSet.empty(), 1)` is refused at load, 'expected Set[T = Int64], got LSet': the provider's `empty()`, its `T` unwritten, is not admitted at `Set[T = Int64]`; `LSet.insert(LSet.empty(), 0)` is. (f) A provider member typing a second argument by its own type (`union(s1: LSet, s2: LSet)`) is refused at load: the spec's `s2` admits any provider, which (6) keeps. (g) In a rule body qualified `Set.empty()` is refused at load while the imported bare `empty()` loads and answers undecided: one call, two answers by spelling; (3) refuses both. NOT MEASURED: whether the rewriter reads `Set`'s laws at a provider's carrier (`union(HashSet.empty(), s)` against `union(empty(), ?s)`, whose `empty` is `Set.empty`); computation does not depend on it, the provider's own operations answer.

WHAT IT MOVES. The ticket's rows and WI-20260926-K4JGC's 18 are restated with `HashSet.empty()` (their truth) and with literals (their truth, through the ladder); a row over a bare `Set.empty()` is a load refusal. WI-20261017-CK7PP's `Set.empty()` rows stay refusals. WI-20261125-SCPW9's codec reads and writes a value at `Set` as a `Set.insert` / `Set.empty` chain (term_ser.rs `SET_EMPTY`): a set in data becomes a provider's value, and a field typed `Set` is read through the ladder. Spec text, wording with the user before it changes: kernel-language §8.3 ('`Set` and `Map` are the first non-structural instances (`eq({1,2}, {2,1})` holds ...'), its `some({1,2}) = some({2,1})` line, §2's literal row ('desugared by typing to concrete constructors': through the ladder); proposal 068 §2.3 (the route taken). The split into tickets is to be agreed with the user before anything is filed.

### 2026-11-30T15:38:56Z — feedback — user

SPLIT AGREED WITH THE USER 2026-11-30. THIS TICKET: set.anthill without its own rules and its own `eq`, with an element walk; the new `HashSet` providing `Set`; dispatch on the first argument in operation and rule bodies; `Set.empty()` alone refused in both spellings (measured (g)); the typer admitting `HashSet.empty()` with `T` unwritten at `Set[T = X]` (measured (e)); the ticket's rows and K4JGC's 18 restated over `HashSet`. FIRST, an INTERIM: a rule-body comparison over a set literal answers UNDECIDED, not false, so `not({1, 2} = {2, 1})` stops proving a falsehood now; WI-20261130-DYA44 replaces it with the ladder. MEASURED HERE FIRST, filed apart only if too big to do inline: a rule body pairing a provider's value with its dictionary at a `Set` place (measured (d)); it is 073 §2 in rule bodies, for any sort with abstract values, not `Set`'s alone. FILED: WI-20261130-C77F3 (`SortedSet` provides `Set`, after this ticket: it supplies the element walk added here) and WI-20261130-DYA44 (the literal ladder and the codec, after this ticket and C77F3: the ladder's two rungs are their providers).

### 2026-11-30T17:52:04Z — feedback — user

CORRECTION 2026-11-30 to the route's point (1): `Set`'s `operation eq` STAYS, a member each provider supplies like `contains` or `union` (point (6): its second argument is any `Set`), and so do `provides PartialEq[T = Self]` / `provides Eq[T = Self]`, so code typed at `Set[T = X]` alone compares two sets with `=`. What goes is the relational rules alone: `eq :- subset, subset`, `subset`, `contains`. INTERIM delivered in 036b8e4da: a `Set` operation over a set literal is undecided (`is_set_operation_over_a_literal`, evaluate.rs); wi_qcj0b_set_literal_interim_test.

### 2026-11-30T20:57:39Z — feedback — user

STATE 2026-11-30, checkpoint on branch wi-qcj0b-set-providers (WIP, not green). DECIDED WITH THE USER since the split: (1) the literal ladder is folded into this ticket (it was WI-20261130-DYA44's): a set literal that is a set's value, in an operation body and a rule's own term, is desugared by typing to `HashSet.insert(… HashSet.empty[T = X]() …, e)` (constructor.rs desugar_set_literal / set_literal_provider / literal_is_a_set_value; in a rule body built as a compound expression evaluated whole); (2) `Set.empty()` written alone stays refused (decision 3 kept); (3) `Set.eq` is renamed `Set.sameElements` (option A): `Set provides PartialEq[T = Self, eq = sameElements]`, and a provider's own `eq` compares two of its own values (`HashSet.eq(a: HashSet, b: HashSet) = sameElements(a, b)`), since one member serving both met a plain value at its `Set` parameter through the PartialEq dictionary. Also in the tree: set.anthill without its relational rules, with `elements`; hashset.anthill (over `Map`, provisions written at `HashSet[T = T]`); WI-650's check exempting a carrier its providers implement (rule_requirements.rs); a member's result read at the call (instances.rs member_result_at_call). MEASURED: operation-body literals answer their truth (=, !=, contains, intersection, union, nesting, typed, empty, `=` at `Set`); rule-body =, !=, not, contains and nesting do. NOT HERE: a rule body pairing a provider member's result or a bound variable at a `Set` place, filed with the user as WI-20261130-VB19N; those rule-body cases stay undecided. REMAINING: 44 anthill-core rows (old expectations, SetLiteral patterns over a `Set`, rows written with bare `Set.empty()` / `Set.eq`, message changes, wi_swphb's `Box` without `Hash`, wi4gbqv's untyped `{}`, wi285's prelude-less KB, wi_3hn0n / wi_q0093 reading a literal's elements, the stdlib-only load controls wi931 / brt4y); spec text; /code-review.

