## Attributes

- id: WI-20261205-ZJNDG-two-test-controls-fail-on-main
- created: 2026-12-05T11:13:24Z

- status: Claimed
- status_agent: claude
- status_at: 2026-12-20T18:29:23Z

- acceptance: cargo-test

- tags: test-infra

## Description

TWO TEST CONTROLS FAIL ON MAIN, AND HAVE SINCE NOVEMBER, UNTICKETED: `ANTHILL_TYPER_ORACLE=1` panics at nearly every load of anthill-core (three sealed stdlib bodies are rewritten when typed again), and `ANTHILL_TEST_FRESH_LOAD=1` fails six rows. While they fail, neither can judge a change. The oracle is "the control that nothing was skipped that should have been typed" (rustland/CLAUDE.md). The three load recipes "must give every test the same verdict". Filed with the user 2026-12-05.

RECORDED, NOT TICKETED. The oracle failed on main on 2026-11-17. WI-20261117-22S8N's delivery names the three rewritten bodies, the `anthill.cli.parse` classifications and `Additive.neg` in a proposal-074 fixture, "so it measures nothing here". WI-20261117-8J8NG: "it cannot control this change until that is fixed". The six fresh rows were recorded on 2026-11-26 (WI-20261102-YX17K: "Pre-existing under ANTHILL_TEST_FRESH_LOAD=1, same on HEAD, not ticketed: 6"), and at each stage of WI-20261127-V69PS since.

MEASURED 2026-12-05. The same rows fail with the same messages (symbol ids masked) on de776da66 (2026-12-01, before WI-20261127-DAPCN's S2 and V69PS's code), on eee2ed315, and on V69PS's uncommitted S3.4 tree.

(1) THE ORACLE. Over anthill-core at opt-level 2, on the S3.4 tree: 1 508 passed, 10 733 failed. A load reports that the bodies of `anthill.prelude.Delay.delayForce`, `List.foldLeft` and `List.foldRight` were REWRITTEN: typing the sealed body again stores a new tree (`oracle_compare`, kb/typing/sealed.rs, compares the stored `Rc`). Each of the three applies a function value. Ten rows were read for the rest:
  - wi_5cz9f_named_provider_test (seven rows) and wi_2ksaa's `a_sort_nothing_provides_is_its_own_provider`: typing a sealed body again reports "type mismatch in anthill.prelude.Additive.neg.dispatch … no provider is chosen here: `….ProjAdditive` provides it but leaves `X` open".
  - wi_je2mt's `a_provision_that_leaves_its_type_var_out_is_refused_once`: twice "type mismatch in anthill.prelude.Hash.hash.dispatch … unresolved: anthill.prelude.Eq[T = (_1: String, _2: String)]"; a call classified differently in `PartialEq.neq` (was `DeferToDictionary`), `realization.platform.ExecutionPlatform.eq` and `Tool.eq`; a goal of a sealed rule of `PartialEq.eq` classified differently.
  - wi_4zrtg's `a_sealed_librarys_own_files_presented_again_are_refused`: a call classified differently in five `anthill.cli.parse` operations (`check_required`, `find_dashed_param`, `find_spec`, `has_binding`, `next_positional`), now `ConcreteApplyWithin`. This row reports no rewritten body.

(2) THE FRESH RECIPE. Six rows of anthill-core fail:
  - wi_2ksaa's `a_sort_nothing_provides_is_its_own_provider` and wi_5cz9f's `a_named_providers_parameters_by_every_spelling`, `t11_a_named_provider_fixes_its_parameters` and `two_sites_at_two_x_answer_through_their_own`: the load is refused, "139:35: type mismatch in anthill.prelude.Additive.neg.dispatch … no provider is chosen here: `….ProjAdditive` provides it but leaves `X` open".
  - wi_5cz9f's `a_goal_nothing_answers_is_refused_about_its_type_not_as_a_cycle`: the same refusal beside the one the row asserts (31:28, `Additive.add.dispatch` at `Bool`).
  - wi_64272's `a_later_load_may_not_make_a_sealed_specs_member_a_row`: two `Monad` refusals where one is asserted, `provides Monad[M = Option]` (33:3) and `Result`'s.
One load over the stdlib and a program types the stdlib's `Additive.neg` with the program's `ProjAdditive` present: an ORDER difference (rustland/CLAUDE.md). 64272's subject is a later load.

WHERE: not located, and not bisected before 2026-11-17. `Additive.neg` under a proposal-074 fixture's `ProjAdditive` is in both lists, so one cause may be behind part of both.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh).
  (1) `ANTHILL_TYPER_ORACLE=1 ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core` passes. A sealed body typed again comes back unchanged. Where the oracle compares something that does not change a meaning, the oracle is corrected, with the measurement at its site. A later load that changes how a sealed body reads is refused for it (`LoadError::ChangesSealedCode`), not excused.
  (2) `ANTHILL_TEST_FRESH_LOAD=1 ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core` passes. Each of the six rows gives the shared base's verdict, or is pinned by name to the recipe it needs, with its reason at its site (wi_rah0z's PINNED list).

CONTROLS. Each fix backed out brings its finding back: record that at the fix's site. The shared base, `ANTHILL_TEST_TWO_STEP_LOAD=1` and scripts/families.sh stay green.

## Changes

### 2026-12-20T17:45:43Z — feedback — claude

MEASURED 2026-12-20, found running the recipe controls of WI-20261011-6GMCN. `ANTHILL_TEST_FRESH_LOAD=1 ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core` on 53344b6d5 with 6GMCN's uncommitted change: 13 binaries, 12 655 passed, 3 failed, 9 ignored. The five `Additive.neg` rows of (2) now PASS (wi_2ksaa's `a_sort_nothing_provides_is_its_own_provider`; wi_5cz9f's `a_named_providers_parameters_by_every_spelling`, `t11_a_named_provider_fixes_its_parameters`, `two_sites_at_two_x_answer_through_their_own`, `a_goal_nothing_answers_is_refused_about_its_type_not_as_a_cycle`). Three fail. (a) wi_64272's `a_later_load_may_not_make_a_sealed_specs_member_a_row`, still, but now with NO refusal where one is asserted (`left: 0`, errors `[]`; 2026-12-05 it was two `Monad` refusals). Its subject is a later load, which one call over the stdlib and the program is not. (b) Two rows NOT in this ticket's list, the same panic: wi818_executable_backing_test's `sld_head_law_still_proves_once` and wi_wf14z_clause_typed_as_a_whole_test's `a_projection_in_a_result_is_read_off_the_argument`: "tuple view: positional label `_4` not interned — a tuple value of that width was built outside eval, the typer and the loader" (kb/term_view.rs:550, `tuple_positional_key`). Both pass on the shared base. The same three fail with the same messages on 53344b6d5 itself (a worktree at HEAD, fresh recipe, 6 runs out of 6), so they are older than 6GMCN. The wi818 panic is IN THE LOAD (its first `load_errors_of`, the program with `picktail`): `load_all_with` -> `type_check_sorts` -> `type_rule_bodies` -> `dispatch_calls_in_occ` -> `check_apply_call` -> `push_effect_with_guard_discharge` -> `guarded_atom_value_refuted` -> `conjunct_refuted` -> `prove_from_gamma` -> `resolve_typed` -> `SearchStream::step_init` -> `reify_value_on` -> `substitute_occurrence` -> `mentions_var` -> `Value::named_keys`: a guard's proof reifies a tuple VALUE of width 4 or more before anything in that one load has interned `_4`. Not read: which rule body, which tuple, the wf14z backtrace. Not bisected: when the two rows started failing, between 2026-12-05 and 53344b6d5. The oracle half (1) was not run.

### 2026-12-20T22:15:44Z — feedback — claude

FIRST PART DELIVERED in cba95ed74 (claimed 9ca62bb75); the ticket stays claimed for the rest. (2) THE FRESH RECIPE: the three rows failing on 2026-12-20 are closed. wi818's and wi_wf14z's "`_4` not interned" was a real load crash, not the recipe's: a dictionary's `ops` tuple (`DictionaryOps::from_pairs`) never interned its `_N` labels; a guard's proof reads it (`isEmpty(Instance(<dict>, v))`), and a program whose abstract spec has more operations than the library interns labels for (`_33`) panicked in the product's order too. `from_pairs` interns them. wi_64272's row is pinned to `LoadRecipe::TwoStep`, its subject a later load. Rows: wi_zjndg_dictionary_ops_labels_test (2). (1) THE ORACLE: the REWRITTEN finding is closed — typing a body again spread a stored tupled application of a function value and gathered it anew, a new tree wrapping the old provenance, at every typing; gather now hands back the call it came from. Row: wi_zjndg_body_typed_again_test (1). Back-outs measured, in the commit. LEFT, under ANTHILL_TYPER_ORACLE=1 (MEASURED on cba95ed74's tree, before formatting): anthill-core's 12 smaller binaries 1 683 / 0; wi_tests 10 930 passed, 2 failed, then SIGSEGV after its last rows started (its 48 unreported rows pass alone, its last 600 in parallel twice; a rerun stopped at 5 777 rows, the same 2 failures, no crash by then). (a) wi_05zqe's `a_witness_at_every_type_answers_a_builtin_operator`, not in this ticket's list: the sealed `Additive.sub`'s two calls were `DeferToDictionary` and are `PinNow` (the program's witness) when typed again in the program's load. (b) wi_4zrtg's `a_sealed_librarys_own_files_presented_again_are_refused`, as recorded: five `anthill.cli.parse` calls unclassified in the sealed bodies, `ConcreteApplyWithin` typed again. (c) the SIGSEGV, if it reproduces. Gate on cba95ed74's tree: 13 757 / 0 / 26.

