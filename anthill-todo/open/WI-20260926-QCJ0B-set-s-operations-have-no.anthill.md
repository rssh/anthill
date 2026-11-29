## Attributes

- id: WI-20260926-QCJ0B-set-s-operations-have-no
- created: 2026-09-26T09:50:55Z

- status: Open
- status_agent: user
- status_at: 2026-09-26T09:50:55Z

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

