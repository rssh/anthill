Tests written in the final form that pass only after a later part:
- S4 (a written `fill` goal at the type parameter of the rule's sort): wi_fheek own_variable_of_a_declared_sort, own_names_run_on; wi_zz7ph (cli) a_variable_that_nothing_gives_a_sort, the_verdicts_are_of_the_carrier
- rest of S3.2 (the type a pattern variable of a head writes): wi_fheek a_construction_crosses…, the_verdicts
- step 4 (query `div(6, ?b, ?r)` is refused at load): wi863 an_unbound_divisor_delays

- `wi_krbx3_check_runs_first_test::a_written_check_runs_to_its_end` (second row, `rule of(?d: Digit, ?z) :- ?z <=> half(?d), digits(?d)`): for an argument with no value the deep `check` of the column is dropped when the rule opens (`untrusted_column_drops`), and the `fill` stands AFTER the body, so `half` runs with `digit(50)`. S4 puts the `fill` in front, in the caller. S4 OWES: a waiting `fill` goal carries the mark `FrameGoal::check` too, so that it wakes before an operation. Programs: `pv/digit.anthill`, `pv/d3.anthill` (queries `b`, `e`, `f`).
- `wi_dey66` (`value`, `valuem`, `overlapping`): a typed column at `List[Int64]` lists `[?_, …]` without end.
- wi_jy1xe a_discharge_s_binders_are_bound (`not_succ_closed`): the typed column of `nat` tests the constant that stands for `?x` of `forall(?x)`, and refuses it, so `!(forall(?x), nat(?x) -: nat(s(?x)))` holds. The last commit's build gives the same wrong answer for the typed program: an older fault. S4 leaves the test of a typechecked call out; look at a written `check` too.
- wi_krbx3_check_runs_first a_comparison_that_waited…, a_written_check… (second row): the caller is typed, so the deep `check` is dropped and the `fill` stands after the body.
- wi_7ypgm an_entity_carried_op_call…: a run-time goal `append(?a0, …)` with a variable of no type.
WAIT FOR THE REST OF S3.2 (prover, anthill-cli):
- wi_fheek an_own_variable_of_a_declared_sort…, own_names_run_on…; wi_zz7ph_law_lowering a_variable_that_nothing_gives…, the_verdicts_are_of_the_carrier (`v_refl`): `SortDomainFill[T].fill(?b)` at a parameter of the sort or the rule, with no requirement written.
- wi_fheek a_construction_crosses…, the_verdicts (`fheek_ctor`): a goal at the column `some(?x: Float)`, a pattern with a typed variable.
