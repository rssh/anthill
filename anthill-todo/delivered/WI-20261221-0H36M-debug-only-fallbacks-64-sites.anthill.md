## Attributes

- id: WI-20261221-0H36M-debug-only-fallbacks-64-sites
- created: 2026-12-21T11:47:16Z

- status: Delivered
- status_agent: claude
- status_at: 2026-12-25T12:28:01Z

- acceptance: cargo-test

- tags: typing

## Description

DEBUG-ONLY FALLBACKS: 64 sites in anthill-core's `src/kb/` and `src/eval/` write `debug_assert!(false, …)` and then fall back — return `None`, an empty value, or a guess — so a debug build panics where a release build goes on with a silent wrong answer. The development principles say avoid fallbacks, and prefer a loud error over a silent skip. Filed with the user 2026-12-21, from the code-size survey's flagged `requirement_goal` (`kb/typing/provision.rs`): its fallback was a goal with no bindings at a guessed dictionary slot. MEASURED that day unreached by the suite (which runs with debug assertions on) and by a program's own `SortRequiresInfo` rows of six spec shapes, and made a panic in every build, with its twin in `kb/typing/requires.rs` (a provision condition with no readable spec head).

BY FILE (2026-12-21, after that change): resolve.rs 10, load.rs 8, node_occurrence.rs 7, mod.rs 5, persist_subst.rs 3, value_type.rs 3, value.rs 2, defaults.rs 2, extent.rs 2, term_view.rs 2, effects.rs 2, provides_index.rs 2, requires.rs 2, and one each in eval.rs, pattern.rs, proof_verify.rs, simp_rewrite.rs, apply.rs, callable.rs, candidates.rs, elaborate.rs, relation.rs, result.rs, rules.rs, signature.rs, type_preds.rs, unify.rs. Counted by `debug_assert!\(\s*false` over the files.

PER SITE, decided and said at the site: (a) an internal invariant no program reaches — a panic in every build, naming the invariant and how it was measured unreached (a green gate measures what the suite reaches; a site a program could reach needs the program tried, as `requirement_goal`'s was); (b) a state a program can reach — a load error or a typed diagnostic where it is met, with a test that drives it and its back-out; (c) a deliberate degrade — its reason stated at the site and the assertion removed, so the two builds agree.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): no `debug_assert!(false, …)` followed by a fallback remains in anthill-core's `src/`; each site is (a), (b) or (c) with its reason at its site; a site moved to (b) has its test; scripts/test.sh and scripts/families.sh green.

## Changes

### 2026-12-25T07:16:42Z — feedback — user

2026-12-25, with the user: the site kb/simp_rewrite.rs:2000 (try_expand_macro, a macro result that is no node) is moved to its own ticket, WI-20261225-FAX95, which depends on the macro interface (WI-20261225-1H9JM). It is outside this ticket's acceptance; the other step-2 sites stay here.

### 2026-12-25T12:27:58Z — feedback — user

DELIVERED 2026-12-25 with the user ("yes"). The count: 51 real sites, not 64 — the rest of the `debug_assert!\(\s*false` matches the description counted were comments recording what a site once did, or neighbours written another way (folded in where they had the same pattern). Step 1 (f631ee808): 39 of the 51, plus 5 neighbours. Step 2, eleven batches: e43b893ee, ebb416267, 4a620affb, 974c9dbe3, ab7d4b8b6, 846899bda, aadc98f1e, 45f25cadb, a8c2f9b70, 6439b389e (the node-carrier fact bracket, found here and fixed inline), 98651b626 (OperationInfo / ProvisionMemberInfo refused at load and at the run-time door). Moved out with the user: kb/simp_rewrite.rs:2000 (a macro result that is no node) to WI-20261225-FAX95, depending on the reflect interface review WI-20261225-1H9JM. ACCEPTANCE as measured on 98651b626: no `debug_assert!(false, …)` followed by a fallback remains in anthill-core's src/ but the moved site; each site is (a), (b) or (c) with its reason at the site; a site moved to (b) has its test; scripts/test.sh 13 899 / 0 / 26 (36 binaries) and scripts/families.sh green. Filed along the way, with the user: QW0DK (PreOpened), FVYY9, PZAYF, DAVAZ, AQJ2X, 1H9JM, FAX95, 4AJ2B, 273QN.

