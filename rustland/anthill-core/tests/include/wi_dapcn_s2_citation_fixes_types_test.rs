//! WI-20261127-DAPCN S2 — A CITATION FIXES THE TYPES OF THE RELATION IT CITES, at load, as an
//! operation's call fixes its type parameters (proposal 060.1 §9 item 2; §8.19–§8.22). A variable
//! of a cited relation's column type — the `?t` a head's bound writes, a slot it leaves
//! unwritten, an open slot of an inferred column — is fixed at the citation by its arguments,
//! its bracket, the type it is expected at, or another goal of its clause; one the citing
//! clause's head reaches is that clause's own citation's to fix. A citation that fixes it by
//! none is refused at load, naming the column and the slot left open: a rule-body goal, a
//! written query, a constraint's goal, an operation body's citation. Until S2 such a variable
//! was read off each value when the relation ran ("uncited, the value decides", 060.1 §8.9,
//! §8.10, withdrawn by §9).
//!
//! What fixes it is what fixes an operation's type parameter ("same inference process as with
//! operation", §8.20):
//!
//!   * a CONSTRUCTION at every instance of a slot it writes nothing at — `n2(ok(value: "s"))`'s
//!     `E`, `[]`'s and `nil`'s element (§8.20, `ClauseConstraints::every_instance`), written at the
//!     goal or made a variable's value by a `<=>` (`?l <=> [], lst(?l)`); one that writes a
//!     variable there (`err(error: ?x)`) fixes nothing;
//!   * a construction at a sort with abstract values, read through its sort's provision
//!     (`intBag(n: 1)` at `Bag[E = ?e]`, `constrain_constructed`);
//!   * a LAMBDA, typed by its body and checked as an operation's argument is, by conformance
//!     (§8.19, §8.21, `LatePosition::LambdaArg`): `cc(lambda () -> "x", ?r)` fixes `cc`'s row
//!     `?Rho` to the empty one, a pure lambda fits a column that allows an `Error`, a lambda in a
//!     collection or a construction is typed as one at a column is; and a call holding one is
//!     typed whole (`Error.reify(lambda () -> 5, ?r)` the result's `T`), whatever order the
//!     clause writes its goals in;
//!   * the goal's RECEIVER BRACKET (`Box[T = Int64].held(?b)`, `rule_goal_columns_at_goal`), read
//!     in the clause's own terms; and the CLAUSE'S OWN SORT PARAMETERS — one a bracket names
//!     (`Box[T = T].held(?b)` in `sort Box`), and a goal on a relation of the clause's sort, which
//!     stands at the clause's instance as an operation's sibling call does;
//!   * the EXPECTED TYPE of an operation body's citation, a `let`'s annotation or a parameter's
//!     (`settle_citation_type`, `nested_call_arg_hint`), and a query's TYPED VARIABLE (§8.15).
//!
//! S2'S SECOND HALF (§9 items 1–2): AN INTRODUCER NEEDS NO GUARD. `rule tag[T](?x: Wrap[T = T]) :-
//! holder(h: ?x)` declares the type parameter `T` — refused until §9 by WI-582 — and nothing
//! else (`Loader::rule_tvar_vars`; an equation's keeps WI-582's refusal). It is one variable across
//! the relation's clauses (`relation_type_param_var`), RIGID in each body as an enclosing sort's
//! parameter is (a body that fixes it is refused, `rule-type-parameter`), and each citation fixes
//! it — by its own bracket (`tag[T = Int64](?x)`, read into a goal's columns), its arguments, the
//! type it is expected at — or is refused, naming the bracket to write.
//!
//! NOT HERE (§9's stages and decisions): a goal over a relation of facts (§8.22, S3 decides it
//! with the tree); a column whose whole type is a variable, which no check reads; a sort's named
//! requirement slot (§8.2's refusal); a goal under a negation or in a branch of `|`, which the
//! clause does not commit to; a parameter a GUARD bounds — its requirement's routing reads a
//! citation's bracket on it, fixes it or refuses — and, in a relation with one, any column
//! variable but the relation's parameters no guard bounds, since a column may reach the guarded
//! parameter through its spec alone (`rule keep[A](?x: A) :- src(?x), Show[A]`); what is read again from a value
//! (the drained reading, which 077 S3.5c removed): the run-time typing of an operation's relation
//! citation, which its load held, a constraint's guard, held where its clause was typed, and a
//! query a program builds at run time (`KB.execute`), which S2 does not refuse at run time (§8.24
//! is open). The run time's reading off the value is S4's. S3.5c settled each: a citation hands
//! on the goal its load typed, a quantified constraint is typed as one query and its guard runs
//! that typing, and `KB.execute` types its query as a written one, refusals included.
//!
//! ## Back-out
//!
//! Each mechanism made a no-op in place under a switch of its own, one build, run over the 18
//! files the mechanisms reach (663 rows; measured 2026-12-01, after the review of the first cut;
//! none backed out: 663 passed). The first cut's twelve rows and the 0RRQP, W2JP7, 9WVT7, WF14Z,
//! Z2P21, R1W5A, ATVC1, CBRD2 and S1 rows were measured so over the whole `wi_tests` binary first
//! (A–L), and moved no differently.
//!
//! | backed out | fails |
//! |---|---|
//! | A — the refusal at a rule goal, a query, a constraint (`refuse_unfixed_relation_goals`) | [`a_rule_goal_that_leaves_a_column_open_is_refused`], [`a_written_query_that_leaves_a_column_open_is_refused`], [`a_constraint_goal_that_leaves_a_column_open_is_refused`], [`a_construction_at_every_instance_of_a_slot_fixes_it`], [`a_receiver_bracket_fixes_the_slot`], [`an_inferred_columns_open_slot_is_fixed_at_each_citation`], [`a_value_at_every_instance_bound_to_a_variable_fixes_the_slot`], [`a_goal_of_the_clauses_own_cycle_is_held_to_it`], [`a_head_with_no_written_type_fixes_nothing_its_goals_leave_open`], [`the_refusal_names_the_slot_that_is_open`]; `wi_0rrqp…::a_value_whose_element_nothing_fixes_is_refused_at_its_goal`, `…::where_an_argument_fixes_it_the_other_instances_are_dropped`; `wi_kf2sd`'s two CLI rows (measured with the CLI) |
//! | B — the refusal at an operation body's citation (`refuse_unfixed_citation`) | [`an_operation_body_citation_that_leaves_a_column_open_is_refused`], [`a_citation_by_a_rules_label_is_held_to_it`], [`a_free_column_an_arguments_unknown_reaches_is_open`]; `wi_0rrqp…::a_variable_the_citation_leaves_unfixed_is_refused`, `…::the_citation_whole_is_at_the_instance_it_is_expected_at`, `wi_atvc1…::a_citation_through_a_goal_that_leaves_a_parameter_free_is_refused` |
//! | D — a construction at every instance (`note_every_instance_slots`, an empty literal's element) | [`a_construction_at_every_instance_of_a_slot_fixes_it`], [`a_value_at_every_instance_bound_to_a_variable_fixes_the_slot`]; `wi_wf14z…::a_typed_head_admits_a_value_whose_part_its_bound_fixes` |
//! | E — a lambda typed by its body (`LatePosition::LambdaArg`, both sites) | [`a_lambda_in_a_goal_is_typed_by_its_body`], [`a_lambda_at_a_column_is_checked_as_an_argument_is`], [`a_written_querys_lambda_is_held_to_its_column`]; every row of `wi_w2jp7_closure_through_a_head_test` (ten); `wi_r1w5a…::a_pure_function_handed_over_loads` |
//! | F — a goal-form call holding a lambda typed whole (`LatePosition::ResultColumn`) | [`a_call_holding_a_lambda_is_typed_whole`], [`a_call_holding_a_lambda_is_typed_whole_in_any_order`]; the five rows of `wi_9wvt7_bridged_scoped_kb_test`, refused at `loads(?r)` |
//! | G — the goal's receiver bracket read (`rule_goal_columns_at_goal`) | [`a_receiver_bracket_fixes_the_slot`], [`a_goal_on_the_clauses_own_sort_stands_at_its_instance`], [`a_constraint_guard_runs_the_goals_its_typing_gave`] (its `noRecalled`); `wi_z2p21…::an_argument_at_a_column_typed_with_it_fixes_it` |
//! | H — a construction read through its sort's provision (`constrain_constructed`) | [`a_construction_meets_a_spec_through_its_provision`]; `wi_0rrqp…::a_variable_passed_to_a_spec_operation_gets_no_bound`, `wi_wf14z…::a_projection_in_a_result_is_read_off_the_argument` |
//! | I — the expected type read where the relation opens no sort parameter (`settle_citation_type`) | [`an_operation_body_citation_that_leaves_a_column_open_is_refused`], [`a_citation_is_refused_for_what_is_wrong_once`]; `wi_0rrqp…::a_column_a_rule_goal_types_is_read_at_its_type`, `…::a_variable_the_citation_leaves_unfixed_is_refused`, `…::the_citation_whole_is_at_the_instance_it_is_expected_at`, `…::two_clauses_that_take_a_sort_apart_are_one_relation` |
//! | J — a bare citation's argument hinted with its parameter's type (`nested_call_arg_hint`) | [`an_operation_body_citation_that_leaves_a_column_open_is_refused`]; `wi_0rrqp…::the_citation_whole_is_at_the_instance_it_is_expected_at` |
//! | K — what is read again from a value refused as a written query (the drained reading, S3.5c removed it) | `a_constraint_guard_is_decided_as_its_clause_was_typed`, as it stood before 077 S3.5c took the reading off constraints (a guard runs its load's typing; the row is [`a_constraint_guard_runs_the_goals_its_typing_gave`] now); `wi_0rrqp…::a_bound_at_the_callers_parameter_is_checked_through_its_domain_only` |
//! | L — a relation of facts refused as any other (`relation_of_facts`) | S1's seven open-fact rows: `wi1096…::a_longer_literal_and_an_empty_literal_both_decide`, `wi1099…` (two), `wi_cbrd2_bracket_built_dictionary_test` (two), `wi_fdj0e…::a_clause_headed_by_a_type_application_is_refused`, `wi_jb6rs…::a_constructors_bracket_binds_its_sorts_parameters` |
//! | M — a name's clauses read by head functor alone, a label naming none (`relation_of_facts`) | [`a_citation_by_a_rules_label_is_held_to_it`] |
//! | N — a goal on the clause's own sort read at an instance of its own (`at_the_clause_instance`) | [`a_goal_on_the_clauses_own_sort_stands_at_its_instance`]; `wi_atvc1…::a_citation_through_a_goal_that_leaves_a_parameter_free_is_refused` (its `counted`) |
//! | O — a bracket's variables read off the clause's frame and rigids (`in_the_clause_terms`) | [`a_goal_on_the_clauses_own_sort_stands_at_its_instance`] |
//! | Q — a variable a `<=>` makes a value of read as at its construction's slot (`defined_by_a_value`) | [`a_value_at_every_instance_bound_to_a_variable_fixes_the_slot`] |
//! | R — a lambda at a column unified, not checked by conformance (`settle_lambda_arg`) | [`a_lambda_at_a_column_is_checked_as_an_argument_is`] |
//! | S — a lambda's position read unwalked, its row met at a column alone (`settle_lambda_arg`) | [`a_lambda_in_a_collection_is_typed_by_its_body`] |
//! | U — a lambda-holding call read at its declared result at once (`settle_typed_position`'s `last`) | [`a_call_holding_a_lambda_is_typed_whole_in_any_order`] |
//! | V — the unfixed refusal beside an expected type that does not fit (`ExpectedRead::Refused`) | [`a_citation_is_refused_for_what_is_wrong_once`] |
//! | W — the unfixed refusal beside a refused bracket (`refused_bracket_sites`) | [`a_citation_is_refused_for_what_is_wrong_once`] |
//! | X — a constraint's guard read as a written query (`KnowledgeBase::check_guards`) | `a_constraint_guard_is_decided_as_its_clause_was_typed`, as it stood before 077 S3.5c (as K) |
//! | Y — a query's typed variables not read into the goals' typing (`seed_typed_query_variables`) | [`a_typed_query_variable_fixes_its_column`] |
//! | Z — a goal of the clause's own cycle held to nothing (`refuse_unfixed_cycle_goals`) | [`a_goal_of_the_clauses_own_cycle_is_held_to_it`] |
//! | a — a head column of some type, an entity's head, read as fixing its variables (`head_reached`) | [`a_head_with_no_written_type_fixes_nothing_its_goals_leave_open`] |
//! | b — a written query's lambda misfit dropped (`settle_copied_positions`) | [`a_written_querys_lambda_is_held_to_its_column`] |
//! | c — an argument's unknown at a free column not counted (`refuse_unfixed_citation`) | [`a_free_column_an_arguments_unknown_reaches_is_open`] |
//! | d — a goal refused for an argument refused again as open (`refuse_unfixed_relation_goals`) | [`a_goal_refused_for_its_argument_is_refused_once`], [`a_lambda_at_a_column_is_checked_as_an_argument_is`] (its one refusal) |
//!
//! The second half, measured the same way over the 17 files it reaches (500 rows; 2026-12-02):
//!
//! | backed out | fails |
//! |---|---|
//! | n — an unguarded introducer refused again (WI-582, `Loader::rule_tvar_vars`) | [`an_introducer_needs_no_guard`], [`a_rules_type_parameter_is_rigid_in_its_body`], [`each_citation_fixes_a_rules_type_parameter_or_is_refused`], [`a_guarded_parameter_is_its_requirements`]; `wi_5g28a…::an_unbounded_introducer_is_the_rules_type_parameter`, `wi_pw9a0…::an_unbounded_introducer_is_fixed_at_each_citation` |
//! | o — the parameter read as a variable of the clause's own, not rigid (`settle_head_bounds`) | [`a_rules_type_parameter_is_rigid_in_its_body`]; `wi_5g28a…::an_unbounded_introducer_is_the_rules_type_parameter` |
//! | p — a variable of each clause's own for the parameter (`clause_type_frame`) | [`each_citation_fixes_a_rules_type_parameter_or_is_refused`], [`a_guarded_parameter_is_its_requirements`]; `wi_pw9a0…::an_unbounded_introducer_is_fixed_at_each_citation` |
//! | q — the goal's own bracket not read into its columns (`rule_goal_columns_at_goal`) | [`each_citation_fixes_a_rules_type_parameter_or_is_refused`], [`a_guarded_parameter_is_its_requirements`]; `wi_pw9a0…::an_unbounded_introducer_is_fixed_at_each_citation` |
//! | r — a relation that declares a parameter not held at all (the first half's exemption) | [`each_citation_fixes_a_rules_type_parameter_or_is_refused`], [`a_guarded_parameter_is_its_requirements`]; `wi_pw9a0…::an_unbounded_introducer_is_fixed_at_each_citation` |
//! | s — a column whose whole type is the parameter read as one no clause types | [`each_citation_fixes_a_rules_type_parameter_or_is_refused`]; `wi_pw9a0…::an_unbounded_introducer_is_fixed_at_each_citation` |
//! | t — a guarded parameter's bracket read by the clause's typing too | `wi_j9ssg…::a_rule_body_goals_bracket_is_refused_where_nothing_reads_it` (one misfit refused twice) |
//! | u — a relation with a guarded parameter held at every column (the routed narrowing) | [`a_relation_with_guarded_parameters_is_its_routings`]; `wi_cbrd2_no_typed_caller_test::a_composed_dictionary_answers_a_list_and_refuses_an_open_element` |
//!
//!
//! The fixes of the second half's review (2026-12-02), each backed out under a switch of its own,
//! one build, over the 22 files they reach (635 rows; none backed out: 635 passed):
//!
//! | backed out | fails |
//! |---|---|
//! | a — the sigil-free `a: A` read as the parameter form (`Loader::parse_arg_is_rule_type_parameter`) | [`a_sigil_free_column_is_the_rules_type_parameter`] |
//! | b — a rule's introducers cleared where it ends (`Loader::load_rule`) | [`a_rules_introducers_are_its_own`] |
//! | c — a `===` law's introducer refused as an equation's, declaring nothing | [`a_laws_introducer_keeps_wi582s_refusal`] |
//! | d — a bare name rebuilt as its reference (`entity_type_on_builders`' `SortRef` arm) | [`an_unresolved_type_in_a_body_lambda_is_reported`] |
//! | e — the clause's own unguarded parameter read in a goal's bracket (`Loader::goal_call_type_args`) | [`a_goals_bracket_reads_the_clauses_own_parameter`] |
//! | f — a guard's element counted as guarded (`type_param_is_guarded`) | [`a_guards_element_parameter_is_its_requirements`] |
//! | g — guardedness read off every declaring clause (`relation_type_params`) | [`guardedness_is_read_off_every_clause`] |
//! | h — the declared parameter kept in the clauses' join (`generalize_term`'s `keep`) | [`a_parameter_beside_a_clause_that_declares_none_is_kept`] |
//! | t2 — the side holding it kept beside a variable slot (the same) | [`a_parameter_beside_a_clause_that_declares_none_is_kept`] (`lenE`) |
//! | i — the routing's argument check only where the bracket chooses a dictionary (`goal_edge_citation`) | [`a_bracket_fault_is_refused_once`], [`a_goals_bracket_reads_the_clauses_own_parameter`] |
//! | j — a parameter whose bracket is refused not held again (`refuse_unfixed_relation_goals`) | [`a_bracket_fault_is_refused_once`] |
//! | k — a goal whose bracket is unread not held again (the same) | [`a_bracket_fault_is_refused_once`] |
//! | l — a label naming part of its relation refused (`relation_columns_and_params`) | [`a_label_naming_part_of_a_relation_is_refused`] |
//! | m — a cycle goal's misfits reported (`refuse_unfixed_cycle_goals`) | [`a_cycle_goals_misfit_is_reported`] |
//! | n — named type arguments paired by name in the join (`generalize_term`) | [`a_base_clause_at_an_instance_leaves_the_column_open`] |
//! | o — an expected type adopted by conformance (`adopted_by_conformance`) | [`a_wider_expected_row_fixes_the_citation`] |
//! | p — the column a free variable carries the open type into named (`refuse_unfixed_relation_goals`) | [`the_refusal_names_the_free_column`]; `wi_0rrqp…::where_an_argument_fixes_it_the_other_instances_are_dropped` |
//! | q — an argument's unknown held under the routed narrowing (`refuse_unfixed_citation`) | [`an_unknown_at_a_parameter_names_its_bracket`] |
//! | r — the parameter an unknown fills named (the same) | [`an_unknown_at_a_parameter_names_its_bracket`] |
//! | s — a rule's type parameter named in a misfit (`rule_parameters_named`) | [`a_rules_type_parameter_is_named_in_a_misfit`], [`a_goals_bracket_reads_the_clauses_own_parameter`] |
//!
//! PASSES EITHER WAY, BY DESIGN: [`a_drained_citation_is_not_refused_again`] under K — its goal
//! rides the citation's marker, which carries the dictionary its load built and which no query
//! typing reads; the drain K refuses is a goal riding none, the 0RRQP row's at a caller's own
//! parameter. (S2 left a goal over a relation of facts to S3 (§8.22), and its row here, `anyH`,
//! passed either way. S3.4 decides it: `anyH` is refused, naming the receiver bracket —
//! `wi_dapcn_s34_facts_by_type_test`.)
//!
//! NOT BACKED OUT, measured on the first cut instead (the CLI over the review's probes): the
//! columns opened before a bracket binds them (`rule_goal_columns_at_goal`), whose absence
//! overflowed the stack at `Box[T = List[T = T]].held(?b)`; the open slot named from what is open
//! (`open_slot_named`), which named `A` where `B` was open.

use crate::common::{
    assert_refused_naming, interp_for, load_errors_of, load_kb_with, pattern_answer_counts,
    query_pattern_refusals, query_unary,
};
use anthill_core::eval::{HostValue, Value};

/// `holder`'s two facts stand at two instances of `Wrap`; `tagV` holds each, its `?t` the
/// instance, which only a citation can fix.
const PRELUDE: &str = r#"
  import anthill.prelude.{Int64, String, Error, EmptyStream, Result, Relation, List}
  import anthill.prelude.Result.{ok, err}
  import anthill.reflect.SortDomain
  import anthill.prelude.List.{nil}
  sort Colour
    entity red
    entity green
  end
  sort Wrap[T]
    entity wrap(v: T)
  end
  sort Holder[E]
    entity holder(h: Wrap[T = E])
  end
  import NS.Colour.{red, green}
  import NS.Wrap.{wrap}
  import NS.Holder.{holder}
  fact holder(h: wrap(1))
  fact holder(h: wrap(red))
  rule tagV(?x: Wrap[T = ?t]) :- holder(h: ?x)
"#;

fn program(ns: &str, body: &str) -> String {
    format!("namespace {ns}\n{}{}end\n", PRELUDE.replace("NS", ns), body.replace("NS", ns))
}

/// The definite answers the query `pattern` gives at its first argument, as printed.
fn first_answers(kb: &mut anthill_core::kb::KnowledgeBase, pattern: &str) -> Vec<String> {
    use anthill_core::kb::term_view::{TermView, ViewHead};
    let goal = crate::common::query_pattern_term(kb, pattern);
    let written = anthill_core::kb::load::query_goal_as_written(kb, goal.occurrence(0).expect("a typed goal"));
    let first = match TermView::head(&written, kb) {
        ViewHead::Functor { pos_arity, .. } if pos_arity > 0 => TermView::pos_arg(&written, kb, 0)
            .expect("the first argument is readable")
            .to_value(),
        other => panic!("`{pattern}` is no application with an argument: {other:?}"),
    };
    let sols = kb.resolve_typed(&goal, &anthill_core::kb::resolve::ResolveConfig::default());
    sols.iter()
        .filter(|sol| sol.is_definite())
        .map(|sol| {
            let v = kb.reify_value(&first, &sol.subst);
            anthill_core::persistence::print::TermPrinter::new(kb).print_value(&v)
        })
        .collect()
}

/// Call the nullary operation `entry` on a fresh interpreter, as an `Int64`.
fn int(src: &str, entry: &str) -> i64 {
    let mut interp = interp_for(src);
    match interp.call(entry, &HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Int(n)) => n,
        other => panic!("{entry}: expected an Int64, got {other:?}"),
    }
}

/// The definite answers `qn(?r)` gives, as `Int64`s.
fn ints(src: &str, qn: &str) -> Vec<i64> {
    let mut kb = load_kb_with(src);
    let rows = query_unary(&mut kb, qn);
    rows.iter()
        .map(|(v, definite)| {
            assert!(*definite, "{qn}: a definite answer, got {rows:?}");
            crate::common::scalar_int(&kb, v).unwrap_or_else(|| panic!("{qn}: an Int64, got {v:?}"))
        })
        .collect()
}

/// A RULE GOAL THAT LEAVES A COLUMN'S TYPE OPEN IS REFUSED: `tagV(?x)` with `?x` the clause's own
/// fixes no `?t`, which the clause would read off each value. Fixed by the clause's head — the
/// clause's own citation fixes it — or by another goal of the clause, it loads and answers.
#[test]
fn a_rule_goal_that_leaves_a_column_open_is_refused() {
    let ns = "dapcn.s2.goal";
    assert_refused_naming(
        &load_errors_of(&program(ns, "  rule viaLocal(?n) :- tagV(?x), ?n <=> 1\n")),
        &["`tagV`'s column `_1`", "left open at this goal", "Wrap[T = ?t]", "its `T`"],
        "a goal of a variable of the clause's own",
    );
    let src = program(
        ns,
        "  rule viaHead[E](?x: Wrap[T = E]) :- tagV(?x)\n  \
         rule isInt(?x: Wrap[T = Int64]) :- holder(h: ?x)\n  \
         rule viaOther(?n) :- tagV(?x), isInt(?x), ?n <=> 1\n",
    );
    assert_eq!(ints(&src, &format!("{ns}.viaOther")), [1], "fixed by another goal");
    let mut kb = load_kb_with(&src);
    assert_eq!(
        pattern_answer_counts(&mut kb, &format!("{ns}.viaHead({ns}.Wrap.wrap(v: 1))")),
        (1, 1),
        "fixed by the head, the head's citation by its argument"
    );
}

/// A WRITTEN QUERY IS A RULE BODY WITH NO HEAD (060.1 §8.15): `tagV(?x)` is refused, and
/// `tagV(wrap(v: 1))` answers.
#[test]
fn a_written_query_that_leaves_a_column_open_is_refused() {
    let ns = "dapcn.s2.query";
    let mut kb = load_kb_with(&program(ns, ""));
    let refused = query_pattern_refusals(&mut kb, &format!("{ns}.tagV(?x)"));
    assert_refused_naming(&refused, &["`tagV`'s column `_1`", "its `T`"], "the query `tagV(?x)`");
    assert_eq!(
        pattern_answer_counts(&mut kb, &format!("{ns}.tagV({ns}.Wrap.wrap(v: 1))")),
        (1, 1),
        "fixed by the argument"
    );
}

/// A CONSTRAINT'S GOALS ARE A HEADLESS CLAUSE'S (WI-20261023-76KZN): `false :- tagV(?x)` is
/// refused at the goal. A goal its argument fixes is decided against the facts: `no ?v: tagV(wrap(v:
/// ?v)), ?v = 7 -: true` loads and holds — there is no `wrap(v: 7)` — and its twin at `1`, which
/// there is, is violated. The condition writes the binder, as a quantifier's must
/// (WI-20261202-Q6WV3), inside the argument; the test `?v = 7` types it. (A labelled `false :- …`
/// denial is stored and never evaluated, WI-20261023-76KZN, so it could say nothing of the second
/// half.)
///
/// Fails under 077 S3.5c's [Q] (a constraint's guard runs its goals untyped, lowered as before);
/// the design doc's "S3.5c — built" has the table.
#[test]
fn a_constraint_goal_that_leaves_a_column_open_is_refused() {
    let ns = "dapcn.s2.constraint";
    assert_refused_naming(
        &load_errors_of(&program(ns, "  constraint openOne: false :- tagV(?x)\n")),
        &["`tagV`'s column `_1`", "left open at this goal"],
        "a constraint's goal",
    );
    load_kb_with(&program(ns, "  constraint noSeven: no ?v: tagV(wrap(v: ?v)), ?v = 7 -: true\n"));
    assert_refused_naming(
        &load_errors_of(&program(ns, "  constraint noOne: no ?v: tagV(wrap(v: ?v)), ?v = 1 -: true\n")),
        &["integrity constraint", "noOne", "violated"],
        "a goal its argument fixes, decided against the facts",
    );
}

/// AN OPERATION BODY'S CITATION fixes the relation's types as a call fixes its type parameters
/// (WI-270): `tagV.takeN(5)` fixes nothing and is refused; an argument fixes it, and so does the
/// type the citation is expected at — a `let`'s annotation, a parameter's type — each answering
/// the one solution at its instance.
#[test]
fn an_operation_body_citation_that_leaves_a_column_open_is_refused() {
    let ns = "dapcn.s2.op";
    assert_refused_naming(
        &load_errors_of(&program(ns, "  operation bare() -> Int64 effects {Error} = tagV.takeN(5).length()\n")),
        &["`tagV`'s column `x`", "left open at this citation", "its `T`"],
        "a citation nothing fixes",
    );
    let src = program(
        ns,
        "  operation viaArg() -> Int64 effects {Error} = tagV(wrap(1)).takeN(5).length()\n  \
         operation viaLet() -> Int64 effects {Error} =\n    \
         let r: Relation[T = (x: Wrap[T = Colour]), E = {Error}] = tagV\n    \
         r.takeN(5).length()\n  \
         operation take(r: Relation[T = (x: Wrap[T = Colour]), E = {Error}]) -> Int64 effects {Error} =\n    \
         r.takeN(5).length()\n  \
         operation viaParam() -> Int64 effects {Error} = take(tagV)\n",
    );
    assert_eq!(int(&src, &format!("{ns}.viaArg")), 1, "the argument");
    assert_eq!(int(&src, &format!("{ns}.viaLet")), 1, "the `let`'s annotation");
    assert_eq!(int(&src, &format!("{ns}.viaParam")), 1, "the parameter's type");
}

/// A CONSTRUCTION AT EVERY INSTANCE OF A SLOT FIXES IT (060.1 §8.20): `ok(value: "s")` holds no
/// `E`, `[]` and `nil` no element, so each is a value at every instance there, as `lenOf([])`
/// fixes its call's `T`. `err(error: ?x)` writes a variable at `E` and fixes nothing: refused as
/// leaving the column open.
///
/// Fixed at every instance, the slot is one no value stands at, and a typed column reads its
/// `SortDomain` (077 S3.3): each goal is refused at load for THAT (WI-20261216-N0XG2), naming the
/// slot at every instance, never as leaving the column open — and so is the written query. Until
/// N0XG2 each passed WI-857's absence and answered `1`.
#[test]
fn a_construction_at_every_instance_of_a_slot_fixes_it() {
    let ns = "dapcn.s2.every";
    let base = "  rule n2(?r: Result[T = String, E = ?e]) :- true\n  \
                rule lst(?l: List[T = ?e]) :- true\n";
    assert_refused_naming(
        &load_errors_of(&program(ns, &format!("{base}  rule viaErr(?n) :- n2(err(error: ?x)), ?n <=> 1\n"))),
        &["`n2`'s column `_1`", "its `E`"],
        "a variable written at the slot",
    );
    for (rule, goal, relation) in [
        ("viaOk", "n2(ok(value: \"s\"))", "n2"),
        ("viaEmpty", "lst([])", "lst"),
        ("viaNil", "lst(nil)", "lst"),
    ] {
        let errs = load_errors_of(&program(ns, &format!("{base}  rule {rule}(?n) :- {goal}, ?n <=> 1\n")));
        assert_eq!(errs.len(), 1, "{rule}: {errs:?}");
        assert_refused_naming(&errs, &[&format!("at every instance of `{relation}`'s `?e`")], rule);
        assert!(!errs[0].contains("left open"), "{rule}: the slot is fixed, not left open: {errs:?}");
    }
    let mut kb = load_kb_with(&program(ns, base));
    let refusals = query_pattern_refusals(&mut kb, &format!("{ns}.n2(anthill.prelude.Result.ok(value: \"s\"))"));
    assert_refused_naming(&refusals, &["at every instance of `n2`'s `?e`"], "a written query");
}

/// A CONSTRUCTION AT A SORT WITH ABSTRACT VALUES IS READ THROUGH ITS SORT'S PROVISION, as an
/// operation's argument is: `intBag(n: 1)` at `Bag[E = ?e]` is a `Bag[E = Int64]` under
/// `provides Bag[E = N]`, as `f3(intBag(n: 1))` over `f3[E](x: Bag[E = E]) -> List[T = E]` is a
/// `List[T = Int64]`.
#[test]
fn a_construction_meets_a_spec_through_its_provision() {
    let ns = "dapcn.s2.prov";
    let src = format!(
        "namespace {ns}\n  import anthill.prelude.{{Int64}}\n  \
         sort Bag\n    sort E = ?\n    operation first(b: Self) -> Int64 = 0\n  end\n  \
         sort IntBag\n    sort N = ?\n    entity intBag(n: N)\n    provides Bag[E = N]\n    \
         operation first(b: Self) -> Int64 = 7\n  end\n  \
         rule dict2(?x: Bag, ?r: Int64) :- Bag.first(?x, ?r)\n  \
         rule viaDict(?r: Int64) :- dict2(intBag(n: 1), ?r)\nend\n"
    );
    assert_eq!(ints(&src, &format!("{ns}.viaDict")), [7]);
}

/// A LAMBDA WRITTEN AS A GOAL'S ARGUMENT IS TYPED BY ITS BODY (060.1 §8.19): `cc(lambda () ->
/// "x", ?r)` fixes `cc`'s `() -> String @ ?Rho` at the empty row, the body performing nothing,
/// and answers; a lambda whose result does not fit the column is refused there.
#[test]
fn a_lambda_in_a_goal_is_typed_by_its_body() {
    let ns = "dapcn.s2.lambda";
    let base = "  operation applyThunk[Rho](f: () -> String @ {Rho}) -> String effects {Rho} = f()\n  \
                rule cc(?f: () -> String, ?r: anthill.prelude.String) :- applyThunk(?f, ?r)\n";
    let mut kb = load_kb_with(&program(ns, &format!("{base}  rule viaLambda(?r: anthill.prelude.String) :- cc(lambda () -> \"x\", ?r)\n")));
    let rows = query_unary(&mut kb, &format!("{ns}.viaLambda"));
    assert!(
        matches!(rows.as_slice(), [(Value::Str(s), true)] if s == "x"),
        "one definite `\"x\"`, got {rows:?}"
    );
    assert_refused_naming(
        &load_errors_of(&program(ns, &format!("{base}  rule wrongLambda(?r: anthill.prelude.String) :- cc(lambda () -> 1, ?r)\n"))),
        &["cc._1", "Int64"],
        "a lambda whose result is no `String`",
    );
}

/// A COLUMN WITH NO WRITTEN TYPE LEAVES NOTHING OPEN AT A GOAL (proposal 060 §3): `mkL`'s body gives a
/// `List[T = ?]`, and its head writes no type, so `mkL(?l)` with an `?l` of its own loads and holds, as
/// it does where the head writes the type (`mkLT`). A head that writes `List`, with its argument left
/// out, is refused there, naming `T`.
///
/// FAILS where a goal reads the types that the rule's body gives: `viaMkL` is refused.
#[test]
fn a_column_with_no_written_type_leaves_nothing_open_at_a_goal() {
    let ns = "dapcn.s2.inferred";
    let base = "  operation emptyL[T]() -> List[T = T] = List.empty()\n  rule mkL(?l) :- ?l <=> emptyL()\n";
    assert_refused_naming(
        &load_errors_of(&program(ns, "  rule mkO(?l: List[?t]) :- ?l <=> []\n  rule viaMkO(?n) :- mkO(?l), ?n <=> 1\n")),
        &["`mkO`'s column `_1`", "List[T = ?", "its `T`"],
        "the written type's open slot",
    );
    let src = program(
        ns,
        &format!(
            "{base}  rule mkLT(?l: List[T = Int64]) :- emptyL(?l)\n  \
             rule viaMkLT(?n) :- mkLT(?l), ?n <=> 1\n  rule viaMkL(?n) :- mkL(?l), ?n <=> 1\n"
        ),
    );
    assert_eq!(ints(&src, &format!("{ns}.viaMkLT")), [1]);
    assert_eq!(ints(&src, &format!("{ns}.viaMkL")), [1]);
}

/// A CALL HOLDING A LAMBDA IS TYPED WHOLE, as an operation body types it (060.1 §8.21):
/// `Error.reify(lambda () -> mayBoom(), ?r)` is a `Result[T = Int64, E = Boom]` — its `T` the
/// lambda's result, its `E` the join of what the body raises — so `mk`'s column is fixed and
/// `mk(?r)` with an `?r` of its own loads and answers. Read at the call's declared result, the
/// column was `Result[T = ?X, E = ?T1]`, and the goal left both open.
#[test]
fn a_call_holding_a_lambda_is_typed_whole() {
    let ns = "dapcn.s2.reify";
    let src = program(
        ns,
        "  sort Boom\n    entity boom\n  end\n  \
         operation mayBoom() -> Int64 effects {Error[Boom]} = 5\n  \
         rule mk(?r: anthill.prelude.Result[Boom, Int64]) :- Error.reify(lambda () -> mayBoom(), ?r)\n  \
         rule viaMk(?n) :- mk(?r), ?n <=> 1\n",
    );
    assert_eq!(ints(&src, &format!("{ns}.viaMk")), [1]);
}

/// THE GOAL'S RECEIVER BRACKET FIXES THE SORT'S PARAMETER in the cited relation's columns:
/// `Box[T = Int64].held(?b)` loads and answers the one `Int64` box; `Box.held(?b)` is refused.
#[test]
fn a_receiver_bracket_fixes_the_slot() {
    let ns = "dapcn.s2.recv";
    let base = "  sort Box[T]\n    entity box(v: T)\n    rule held(?b: Self) :- SortDomain[T], stock(b: ?b)\n  end\n  \
                entity stock(b: Box)\n  fact stock(b: Box.box(v: 1))\n  fact stock(b: Box.box(v: \"a\"))\n";
    assert_refused_naming(
        &load_errors_of(&program(ns, &format!("{base}  rule viaNone(?n) :- Box.held(?b), ?n <=> 1\n"))),
        &["`held`'s column `_1`", "its `T`"],
        "no bracket",
    );
    let src = program(ns, &format!("{base}  rule viaBracket(?n) :- Box[T = Int64].held(?b), ?n <=> 1\n"));
    assert_eq!(ints(&src, &format!("{ns}.viaBracket")), [1]);
}

/// A RELATION AN OPERATION BODY CITES IS DRAINED AT RUN TIME, its goal opened at the call's
/// values: `tag3(e)` arrives as `tag3([], ?x)`, which leaves `?t` open as written, but the
/// citation was held to §9 at load, where `e`'s type fixed it. Since 077 S3.5c the relation
/// carries the goal its load typed (`Value::Relation`'s `typed`), and the drain runs it as it is.
/// PASSES EITHER WAY, BY DESIGN (the module's back-out K): this goal rides its citation's marker,
/// which no query typing reads.
#[test]
fn a_drained_citation_is_not_refused_again() {
    let ns = "dapcn.s2.drain";
    let src = program(
        ns,
        "  rule tag3(?w: List[T = Wrap[T = ?t]], ?x: Wrap[T = ?t]) :- holder(h: ?x)\n  \
         operation f(e: List[T = Wrap[T = Colour]]) -> Int64 effects {Error} = tag3(e).takeN(5).length()\n  \
         operation g() -> Int64 effects {Error} = f([])\n",
    );
    assert_eq!(int(&src, &format!("{ns}.g")), 1, "the solution at `Colour`");
}

// ── What the review of S2's first cut found (DAPCN, 2026-12-01) ─────────────────────────────

/// A GOAL ON A RELATION OF THE CLAUSE'S OWN SORT STANDS AT THE CLAUSE'S INSTANCE, and its receiver
/// bracket is read in the clause's own terms. Inside `sort Box[T]`, `held(?b)` with no bracket and
/// `Box[T = T].held(?b)` read `held` at the clause's own `T`, as an operation's sibling call is read
/// (`place_sibling_call_at_callers_instance`); `Box[T = U].held(?b)` in `sort Outer[U]` reads it at
/// the clause's `U`; under a head's bound at `T` the bracket's `T` is the bound's. The first cut
/// read the bracket into the relation's own variable before opening the columns, which renamed what
/// the bracket wrote: each was refused as leaving `T` open, and `Box[T = List[T = T]].held(?b)`
/// bound the variable to a type holding itself — the load overflowed the stack.
///
/// 077 S3.5d — `held`'s column is typed at `Self`, so each goal passes `held` the `SortDomain` at
/// the type it puts the sort's parameter at. From S3.5d until 077 S3b.6b+, a clause held one at
/// its sort's parameter only through a column of its own that carried it. Since proposal 077.1 stage 3
/// `held`, which tests a value at `T`, writes the requirement `SortDomain[T]`, and so does each rule that
/// calls it: each answers the one box at a citation that fixes the parameter (`viaBare`, …), with a
/// column at the parameter and without one.
#[test]
fn a_goal_on_the_clauses_own_sort_stands_at_its_instance() {
    let ns = "dapcn.s2.own";
    let written = program(
        ns,
        "  sort Box[T]\n    entity box(v: T)\n    rule held(?b: Self) :- SortDomain[T], stock(b: ?b)\n    \
         rule bare(?n) :- SortDomain[T], held(?b), ?n <=> 1\n    \
         rule own(?n) :- SortDomain[T], Box[T = T].held(?b), ?n <=> 1\n    \
         rule nested(?n) :- SortDomain[T], Box[T = List[T = T]].held(?b), ?n <=> 1\n  end\n  \
         sort Outer[U]\n    entity outer(u: U)\n    rule other(?n) :- SortDomain[U], Box[T = U].held(?b), ?n <=> 1\n  end\n  \
         entity stock(b: Box)\n  fact stock(b: Box.box(v: 1))\n",
    );
    let written = written.replace(
        "  entity stock(b: Box)\n",
        "  entity stock(b: Box)\n  fact stock(b: Box.box(v: \"a\"))\n  fact stock(b: Box.box(v: [1]))\n  \
         rule viaBare(?n) :- Box[T = Int64].bare(?n)\n  rule viaOwn(?n) :- Box[T = Int64].own(?n)\n  \
         rule viaNested(?n) :- Box[T = Int64].nested(?n)\n  rule viaOther(?n) :- Outer[U = String].other(?n)\n",
    );
    for rule in ["viaBare", "viaOwn", "viaNested", "viaOther"] {
        assert_eq!(ints(&written, &format!("{ns}.{rule}")), [1], "{rule}, as written: the one box at its instance");
    }
    let src = program(
        ns,
        "  sort Box[T]\n    entity box(v: T)\n    rule held(?b: Self) :- SortDomain[T], stock(b: ?b)\n    \
         rule bare(?n, ?b: Self) :- SortDomain[T], held(?b), ?n <=> 1\n    \
         rule own(?n, ?b: Self) :- SortDomain[T], Box[T = T].held(?b), ?n <=> 1\n    \
         rule nested(?n, ?b: Box[T = List[T = T]]) :- SortDomain[T], Box[T = List[T = T]].held(?b), ?n <=> 1\n    \
         rule bound(?b: Box[T = T]) :- SortDomain[T], Box[T = T].held(?b)\n  end\n  \
         sort Outer[U]\n    entity outer(u: U)\n    \
         rule other(?n, ?b: Box[T = U]) :- SortDomain[U], Box[T = U].held(?b), ?n <=> 1\n  end\n  \
         entity stock(b: Box)\n  fact stock(b: Box.box(v: 1))\n  fact stock(b: Box.box(v: \"a\"))\n  \
         fact stock(b: Box.box(v: [1]))\n  \
         rule viaBare(?n) :- Box[T = Int64].bare(?n, ?)\n  \
         rule viaOwn(?n) :- Box[T = Int64].own(?n, ?)\n  \
         rule viaNested(?n) :- Box[T = Int64].nested(?n, ?)\n  \
         rule viaOther(?n) :- Outer[U = String].other(?n, ?)\n  \
         rule top(?b: Box[Int64]) :- Box[T = Int64].bound(?b)\n",
    );
    for rule in ["viaBare", "viaOwn", "viaNested", "viaOther"] {
        assert_eq!(ints(&src, &format!("{ns}.{rule}")), [1], "{rule}: the one box at its instance");
    }
    let mut kb = load_kb_with(&src);
    assert_eq!(
        pattern_answer_counts(&mut kb, &format!("{ns}.top({ns}.Box.box(v: 1))")),
        (1, 1),
        "the bound's `T`, fixed at `Int64` by the citation"
    );
    // No `String` box at `Int64`: refused where the query is read, as its clause twin is (077
    // S3.5c item 6, decided with the user 2026-12-07). Before, the query typed, and answered
    // nothing.
    let words = "box.v (entity-field): expected Int64, got String";
    crate::common::assert_refused_naming(
        &crate::common::query_pattern_refusals(&mut kb, &format!("{ns}.top({ns}.Box.box(v: \"a\"))")),
        &[words],
        "no `String` box at `Int64`, as a query",
    );
    crate::common::assert_refused_naming(
        &load_errors_of(&src.replace(
            "  rule top(?b: Box[Int64]) :- Box[T = Int64].bound(?b)\n",
            "  rule top(?b: Box[Int64]) :- Box[T = Int64].bound(?b)\n  rule topS(?n) :- top(Box.box(v: \"a\")), ?n <=> 1\n",
        )),
        &[words],
        "no `String` box at `Int64`, in a clause",
    );
}

/// A RELATION WITH GUARDED PARAMETERS IS ITS ROUTING'S: `lenAt[A = Int64](?l)` loads and
/// answers, as it did before §9, and `lenAt(?l)` is refused once, by the requirement's routing,
/// which names the bracket to write. The first cut refused the first as leaving `A` open, reading
/// no goal's own bracket, and added its refusal beside the routing's at the second; in the first
/// half such a relation was not held to §9 at all, and since the second it is held at its
/// parameters no guard bounds alone — `lenAt` has none.
#[test]
fn a_relation_with_guarded_parameters_is_its_routings() {
    let ns = "dapcn.s2.declared";
    let base = "  import anthill.prelude.{PartialEq}\n  \
                rule lenAt[A](?l: List[T = A]) :- PartialEq[T = A], ?l <=> []\n";
    let src = program(ns, &format!("{base}  rule viaBracket(?n) :- lenAt[A = Int64](?l), ?n <=> 1\n"));
    assert_eq!(ints(&src, &format!("{ns}.viaBracket")), [1]);
    let errs = load_errors_of(&program(ns, &format!("{base}  rule viaNone(?n) :- lenAt(?l), ?n <=> 1\n")));
    assert_eq!(errs.len(), 1, "one refusal: {errs:?}");
    assert_refused_naming(&errs, &["`PartialEq` at `lenAt`'s `A`"], "the routing's refusal");
}

/// A VALUE AT EVERY INSTANCE A `<=>` MAKES A VARIABLE OF FIXES THE SLOT AS WRITTEN AT THE GOAL DOES
/// (060.1 §8.20): `?l <=> [], lst(?l)` is `lst([])`, `?o <=> ok(value: "s"), n2(?o)` is
/// `n2(ok(value: "s"))`, as `let l = []` then `lenOf(l)` is in an operation. The first cut read the
/// variable that holds the construction as holding a value at its slot, and refused each as
/// leaving it open. Each is refused as `lst([])` is, for the slot at every instance whose
/// `SortDomain` the typed column reads (WI-20261216-N0XG2; until then each answered `1`). A
/// variable whose value is the relation's answer still holds one: `twoLists(?y, [])` with `?y` the
/// clause's own, and `cons(head: ?h, tail: nil)`'s `?h`, are refused as leaving the column open.
#[test]
fn a_value_at_every_instance_bound_to_a_variable_fixes_the_slot() {
    let ns = "dapcn.s2.bound";
    let base = "  rule n2(?r: Result[T = String, E = ?e]) :- true\n  \
                rule lst(?l: List[T = ?e]) :- true\n  \
                rule twoLists(?a: List[T = ?e], ?b: List[T = ?e]) :- true\n";
    for (rule, body, relation) in [
        ("viaEmpty", "?l <=> [], lst(?l)", "lst"),
        ("viaOk", "?o <=> ok(value: \"s\"), n2(?o)", "n2"),
        ("viaAlias", "?l <=> [], ?m <=> ?l, lst(?m)", "lst"),
    ] {
        let errs = load_errors_of(&program(ns, &format!("{base}  rule {rule}(?n) :- {body}, ?n <=> 1\n")));
        assert_eq!(errs.len(), 1, "{rule}: {errs:?}");
        assert_refused_naming(&errs, &[&format!("at every instance of `{relation}`'s `?e`")], rule);
        assert!(!errs[0].contains("left open"), "{rule}: the slot is fixed, not left open: {errs:?}");
    }
    assert_refused_naming(
        &load_errors_of(&program(ns, &format!("{base}  rule viaFree(?n) :- twoLists(?y, []), ?n <=> 1\n"))),
        &["`twoLists`'s column `_1`", "its `T`"],
        "a variable of the clause's own at the slot",
    );
    assert_refused_naming(
        &load_errors_of(&program(
            ns,
            &format!("{base}  rule viaCons(?n) :- lst(List.cons(head: ?h, tail: nil)), ?n <=> 1\n"),
        )),
        &["`lst`'s column `_1`", "its `T`"],
        "a variable at a construction's slot",
    );
}

/// A LAMBDA AT A RELATION'S COLUMN IS CHECKED AS AN OPERATION'S ARGUMENT IS, by conformance: a
/// pure lambda fits a column whose row allows an `Error` (`() -> String @ {Error}`), and fixes an
/// open row's tail at the empty row (`{Error, Rho}`); a lambda returning a `List` fits a column
/// returning a `Stream`. Each answers, as the operation the relation calls takes the same lambda.
/// The first cut unified the two, and refused each — the open row twice, its tail left open. A
/// lambda whose result is no `String` is refused once, at the column.
#[test]
fn a_lambda_at_a_column_is_checked_as_an_argument_is() {
    let ns = "dapcn.s2.conform";
    let src = program(
        ns,
        "  import anthill.prelude.{Stream}\n  \
         operation applyE(f: () -> String @ {Error}) -> String effects {Error} = f()\n  \
         rule ce(?f: () -> String @ {Error}, ?r: anthill.prelude.String) :- applyE(?f, ?r)\n  \
         rule viaClosed(?r: anthill.prelude.String) :- ce(lambda () -> \"x\", ?r)\n  \
         operation applyER[Rho](f: () -> String @ {Error, Rho}) -> String effects {Error, Rho} = f()\n  \
         rule cer(?f: () -> String @ {Error}, ?r: anthill.prelude.String) :- applyER(?f, ?r)\n  \
         rule viaOpen(?r: anthill.prelude.String) :- cer(lambda () -> \"y\", ?r)\n  \
         operation firstOf(f: () -> Stream[T = Int64, E = {}]) -> Int64 = 1\n  \
         rule cf(?f: () -> Stream[Int64, {}], ?r: Int64) :- firstOf(?f, ?r)\n  \
         rule viaList(?r: Int64) :- cf(lambda () -> [1, 2], ?r)\n",
    );
    let mut kb = load_kb_with(&src);
    for (rule, want) in [("viaClosed", "x"), ("viaOpen", "y")] {
        let rows = query_unary(&mut kb, &format!("{ns}.{rule}"));
        assert!(
            matches!(rows.as_slice(), [(Value::Str(s), true)] if s == want),
            "{rule}: one definite `{want:?}`, got {rows:?}"
        );
    }
    assert_eq!(ints(&src, &format!("{ns}.viaList")), [1]);
    let errs = load_errors_of(&program(
        ns,
        "  operation applyER[Rho](f: () -> String @ {Error, Rho}) -> String effects {Error, Rho} = f()\n  \
         rule cer(?f: () -> String @ {Error}, ?r: anthill.prelude.String) :- applyER(?f, ?r)\n  \
         rule wrong(?r: anthill.prelude.String) :- cer(lambda () -> 1, ?r)\n",
    ));
    assert_eq!(errs.len(), 1, "one refusal: {errs:?}");
    assert_refused_naming(&errs, &["cer._1 (rule-column)", "Int64"], "a lambda whose result is no `String`");
}

/// A LAMBDA IN A COLLECTION OR A CONSTRUCTION IS TYPED BY ITS BODY, as one written at a column is:
/// `firstOf([lambda () -> 5], ?r)` gives `firstOf`'s `List[T = () -> ?X]` its `Int64`, and answers
/// — with `?r` the clause's own, so the lambda is all that fixes `X`. The first cut read the
/// element's position as the variable it was before the column typed it, and refused the goal as
/// leaving the column open.
#[test]
fn a_lambda_in_a_collection_is_typed_by_its_body() {
    let ns = "dapcn.s2.nested";
    let src = program(
        ns,
        "  operation applyAny[X](f: () -> X) -> X = f()\n  \
         rule firstOf[X](?fs: List[() -> X], ?r: X) :- ?fs <=> [?f], applyAny(?f, ?r)\n  \
         rule viaList(?n) :- firstOf([lambda () -> 5], ?r), ?n <=> 1\n",
    );
    assert_eq!(ints(&src, &format!("{ns}.viaList")), [1]);
}

/// A CALL HOLDING A LAMBDA IS TYPED WHOLE WHATEVER ORDER THE CLAUSE WRITES ITS GOALS IN: the call
/// waits for the receiver its lambda reads (`?p`, typed by later goals), as a call's result does.
/// The first cut read it at its declared result at once, and the clause written call-first was
/// refused for `Result`'s `E` where the one written call-last loaded.
#[test]
fn a_call_holding_a_lambda_is_typed_whole_in_any_order() {
    let ns = "dapcn.s2.order";
    let src = program(
        ns,
        "  sort Boom\n    entity boom\n  end\n  \
         sort Inner\n    entity inner(v: Int64)\n  end\n  \
         sort Outer\n    entity outer(i: Inner)\n  end\n  \
         import NS.Inner.{inner}\n  import NS.Outer.{outer}\n  \
         operation mayBoom(x: Int64) -> Int64 effects {Error[Boom]} = x\n  \
         rule first(?r: anthill.prelude.Result[Boom, Int64]) :- Error.reify(lambda () -> mayBoom(?p.v), ?r), ?p <=> ?w.i, ?w <=> outer(i: inner(v: 5))\n  \
         rule last(?r: anthill.prelude.Result[Boom, Int64]) :- ?w <=> outer(i: inner(v: 5)), ?p <=> ?w.i, Error.reify(lambda () -> mayBoom(?p.v), ?r)\n  \
         rule viaFirst(?n) :- first(?r), ?n <=> 1\n  \
         rule viaLast(?n) :- last(?r), ?n <=> 1\n",
    );
    for rule in ["viaFirst", "viaLast"] {
        assert_eq!(ints(&src, &format!("{ns}.{rule}")), [1], "{rule}");
    }
}

/// AN OPERATION BODY'S CITATION IS REFUSED FOR WHAT IS WRONG WITH IT, ONCE: an expected type that
/// does not fit is the expected-type check's mismatch, not "left open … not the type it is expected
/// at" — which named a slot the expected type writes, and sent the author to the wrong repair; a
/// bracket on a relation's name, which the loader refuses, is not refused again as leaving the
/// column open.
#[test]
fn a_citation_is_refused_for_what_is_wrong_once() {
    let ns = "dapcn.s2.once";
    let errs = load_errors_of(&program(
        ns,
        "  rule tagP(?x: Wrap[T = ?t], ?n: Int64) :- holder(h: ?x), ?n <=> 1\n  \
         operation r() -> Relation[T = (x: Wrap[T = Colour], n: String), E = {Error}] = tagP\n",
    ));
    assert_eq!(errs.len(), 1, "one refusal: {errs:?}");
    assert_refused_naming(&errs, &["r.return", "n: String", "n: Int64"], "the expected type's mismatch");
    let errs = load_errors_of(&program(
        ns,
        "  operation f() -> Int64 effects {Error} = tagV[T = Colour].takeN(5).length()\n",
    ));
    assert_eq!(errs.len(), 1, "one refusal: {errs:?}");
    assert_refused_naming(&errs, &["is a bracket on an operation or a relation"], "the loader's");
}

/// A QUANTIFIED CONSTRAINT IS TYPED AS ONE QUERY, AND ITS GUARD RUNS THE GOALS THAT TYPING GAVE
/// (kernel-language §6.2; 077 S3.5c, the user's choice (a), 2026-12-06). The binder is one
/// variable, and the condition and the body type it together, as λProlog types the `x` of
/// `∀x. C ⊃ B` from all its occurrences:
///
///   * `qq: forall ?x: tagV(?x) -: isInt(?x)` holds. `isInt`'s column puts `?x` at `Wrap[T =
///     Int64]`, so `tagV` is read at `Int64`, and the guard asks the body of `wrap(1)` alone.
///     Before, the guard typed the condition apart, decided over both wraps, and `wrap(red)`
///     violated it (S3.3's [F] pinned that reading here).
///   * `typedOne: one ?w: tagV(?w: Wrap[T = Int64]) -: true` holds. The written type is the
///     variable's type where the guard runs too, so the condition has one answer. Before, the
///     guard read `?w` without its type, found two, and the constraint was violated.
///   * The control, `open: forall ?x: tagV(?x) -: true`, is refused at load: nothing fixes
///     `tagV`'s `T`, as in `viaLocal` (§9 item 2).
///   * `noRecalled` loads, its receiver bracket fixing `Box`'s `T`.
///
/// Fails under [Q] (`qq`, `typedOne`). `open` and `noRecalled` pass under it by design: the load
/// typing that refuses `open` is not what [Q] takes away.
///
/// Fails under 077 S3.5c's [Q] (a constraint's guard runs its goals untyped, lowered as before) and
/// [L4] (a constraint's bounds are not settled); the design doc's "S3.5c — built" has the table.
#[test]
fn a_constraint_guard_runs_the_goals_its_typing_gave() {
    let ns = "dapcn.s2.guard";
    let base = "  rule isInt(?x: Wrap[T = Int64]) :- holder(h: ?x)\n";
    load_kb_with(&program(ns, &format!("{base}  constraint qq: forall ?x: tagV(?x) -: isInt(?x)\n")));
    load_kb_with(&program(ns, "  constraint typedOne: one ?w: tagV(?w: Wrap[T = Int64]) -: true\n"));
    assert_refused_naming(
        &load_errors_of(&program(ns, "  constraint open: forall ?x: tagV(?x) -: true\n")),
        &["`tagV`'s column `_1`", "left open at this goal", "Wrap[T = ?t]", "its `T`"],
        "a constraint whose goals fix no `T`",
    );
    load_kb_with(&program(
        ns,
        "  sort Box[T]\n    entity box(v: T)\n    rule held(?b: Self) :- SortDomain[T], stock(b: ?b)\n  end\n  \
         entity stock(b: Box)\n  entity recalled(b: Box)\n  \
         fact stock(b: Box.box(v: 1))\n  fact stock(b: Box.box(v: \"a\"))\n  fact recalled(b: Box.box(v: 7))\n  \
         constraint noRecalled: no ?b: Box[T = Int64].held(?b) -: recalled(b: ?b)\n",
    ));
}

/// A QUERY'S TYPED VARIABLE FIXES THE COLUMN IT IS AT (060.1 §8.15): `tagV(?x: Wrap[T = Int64])`
/// answers the one `Int64` wrap, `tagV(?x: Wrap[T = Colour])` the one `Colour` wrap. The first cut
/// held the query's goals to §9 before reading its typed variables, and refused both.
#[test]
fn a_typed_query_variable_fixes_its_column() {
    let ns = "dapcn.s2.typedq";
    let mut kb = load_kb_with(&program(ns, ""));
    for (at, value) in [("anthill.prelude.Int64", "1"), (&format!("{ns}.Colour") as &str, "red")] {
        let typed = format!("{ns}.tagV(?x: {ns}.Wrap[T = {at}])");
        assert_eq!(query_pattern_refusals(&mut kb, &typed), Vec::<String>::new(), "{typed}");
        let shown = first_answers(&mut kb, &typed);
        assert_eq!(shown.len(), 1, "{typed}: {shown:?}");
        assert!(shown[0].contains(&format!("wrap(v: {value})")), "{typed}: {shown:?}");
    }
}

/// A WRITTEN QUERY'S LAMBDA IS HELD TO ITS COLUMN AS A RULE BODY'S IS (§8.15): `cc2(lambda () -> 1,
/// ?r)` over `cc2`'s `() -> String` is refused, as the rule-body goal is. The first cut typed it on
/// the query's copy and dropped what it found, and the query answered `?r = 1` where the column
/// returns a `String`.
#[test]
fn a_written_querys_lambda_is_held_to_its_column() {
    let ns = "dapcn.s2.qlambda";
    let mut kb = load_kb_with(&program(
        ns,
        "  operation applyThunk(f: () -> String) -> String = f()\n  rule cc2(?f: () -> String, ?r: anthill.prelude.String) :- applyThunk(?f, ?r)\n",
    ));
    let refused = query_pattern_refusals(&mut kb, &format!("{ns}.cc2(lambda () -> 1, ?r)"));
    assert_eq!(refused.len(), 1, "one refusal: {refused:?}");
    assert_refused_naming(&refused, &["cc2._1 (rule-column)", "Int64"], "the query's lambda");
}

/// A CITATION BY A RULE'S LABEL IS HELD TO §9 AS ONE BY ITS HEAD IS: `tagL.takeN(5)` over `rule
/// tagL: tagT(?x: Wrap[T = ?t]) :- holder(h: ?x)` is refused. The first cut read the name's clauses
/// by head functor alone, found none under the label, and took it for a relation of facts — the
/// citation answered both instances, each read off its value.
#[test]
fn a_citation_by_a_rules_label_is_held_to_it() {
    let ns = "dapcn.s2.label";
    let errs = load_errors_of(&program(
        ns,
        "  rule tagL: tagT(?x: Wrap[T = ?t]) :- holder(h: ?x)\n  \
         operation viaLabel() -> Int64 effects {Error} = tagL.takeN(5).length()\n",
    ));
    assert_refused_naming(&errs, &["`tagL`'s column `x`", "left open at this citation"], "a label's citation");
}

/// A GOAL ON ANOTHER RELATION OF THE CLAUSE'S OWN CYCLE IS HELD TO §9 once the cycle's columns are
/// read: `rb(?y)` in `ra`, `ra(?z)` in `rb`, are refused as the same goal outside the cycle is. The
/// first cut read nothing for such a goal, and held it to nothing.
#[test]
fn a_goal_of_the_clauses_own_cycle_is_held_to_it() {
    let ns = "dapcn.s2.cycle";
    let errs = load_errors_of(&program(
        ns,
        "  rule ra(?x: Wrap[T = ?t]) :- holder(h: ?x)\n  \
         rule ra(?x: Wrap[T = ?t]) :- holder(h: ?x), rb(?y)\n  \
         rule rb(?y: Wrap[T = ?s]) :- holder(h: ?y)\n  \
         rule rb(?y: Wrap[T = ?s]) :- holder(h: ?y), ra(?z)\n",
    ));
    assert_eq!(errs.len(), 2, "each goal of the cycle: {errs:?}");
    assert_refused_naming(&errs, &["`rb`'s column `_1`", "left open at this goal"], "`rb(?y)` in `ra`");
    assert_refused_naming(&errs, &["`ra`'s column `_1`", "left open at this goal"], "`ra(?z)` in `rb`");
}

/// A HEAD COLUMN WITH NO WRITTEN TYPE FIXES NOTHING THAT A GOAL LEAVES OPEN: a caller of `mix` gives
/// no type there (proposal 060 §2), so `rule mix(?x) :- tagV(?x)` is refused, alone and beside `rule
/// mix(?x) :- ?x <=> 5`, naming the repair. The first cut took the head's variable as fixed whatever
/// the column, and `mix(?y)` answered both instances of `Wrap`.
#[test]
fn a_head_with_no_written_type_fixes_nothing_its_goals_leave_open() {
    let ns = "dapcn.s2.some";
    for more in ["", "  rule mix(?x) :- ?x <=> 5\n"] {
        let errs = load_errors_of(&program(ns, &format!("  rule mix(?x) :- tagV(?x)\n{more}")));
        let says = ["at the type of its column `?x`, which it leaves open", "write the type of `?x` in `mix`'s head"];
        assert_refused_naming(&errs, &says, "the goal under a column with no written type");
    }
}

/// THE REFUSAL NAMES THE SLOT THAT IS OPEN: of `pp(?a: ?ta, ?p: Pair[A = ?ta, B = ?tb])`'s column
/// `_2`, `viaHead(?a) :- pp(?a, ?p)` leaves `B` open — the head reaches `?ta` — and the refusal
/// names `B`; an open effect row is shown, and named as the row. The first cut named the first
/// slot that held any variable, `A`, and showed an open row as the pure `() -> String`.
#[test]
fn the_refusal_names_the_slot_that_is_open() {
    let ns = "dapcn.s2.slot";
    let errs = load_errors_of(&program(
        ns,
        "  sort Pair[A, B]\n    entity pair(a: A, b: B)\n  end\n  \
         rule pp(?a: ?ta, ?p: Pair[A = ?ta, B = ?tb]) :- true\n  \
         rule viaHead(?a) :- pp(?a, ?p)\n",
    ));
    assert_refused_naming(&errs, &["`pp`'s column `_2`", "nothing fixes its `B`"], "the open slot");
    let errs = load_errors_of(&program(
        ns,
        "  operation applyThunk[Rho](f: () -> String @ {Rho}) -> String effects {Rho} = f()\n  \
         rule cc(?f: () -> String @ {?Rho}, ?r) :- applyThunk(?f, ?r)\n  \
         rule viaLocal(?n) :- cc(?f, ?r), ?n <=> 1\n",
    ));
    assert_refused_naming(&errs, &["`() -> String @ {?Rho}`", "nothing fixes its effect row"], "the open row");
}

/// A FREE COLUMN AN ARGUMENT'S UNKNOWN REACHES IS OPEN at an operation body's citation: `pairW(wrap(v:
/// []))`'s `b` shares `?t` with the bound `a`, which the empty list fixes at every instance of its
/// element — so `b`'s element is an unknown the answer's value would decide. Refused, as the
/// rule-body goal is. The first cut counted only the clauses' variables, and the citation loaded and
/// failed at run time, reading `b` at the type an annotation gave it.
#[test]
fn a_free_column_an_arguments_unknown_reaches_is_open() {
    let ns = "dapcn.s2.unknown";
    let errs = load_errors_of(&program(
        ns,
        "  sort StockW\n    entity stockW(w: Wrap)\n  end\n  \
         import NS.StockW.{stockW}\n  \
         fact stockW(w: wrap(v: [1]))\n  fact stockW(w: wrap(v: [\"a\"]))\n  \
         rule pairW(?a: Wrap[T = ?t], ?b: Wrap[T = ?t]) :- stockW(w: ?b)\n  \
         operation firstB() -> Int64 effects {Error} = pairW(wrap(v: [])).takeN(5).length()\n",
    ));
    assert_refused_naming(&errs, &["`pairW`'s column `b`", "left open at this citation", "its `List.T`"], "the free column");
}

/// A GOAL REFUSED FOR WHAT AN ARGUMENT WRITES IS NOT REFUSED AGAIN FOR WHAT THAT LEAVES OPEN:
/// `tagV(mkS())` is the call's mismatch, once. The first cut added "left open … nothing fixes its
/// `T` — not its arguments" beside it.
#[test]
fn a_goal_refused_for_its_argument_is_refused_once() {
    let ns = "dapcn.s2.misfit";
    let errs = load_errors_of(&program(
        ns,
        "  operation mkS() -> String = \"a\"\n  rule viaCall(?n) :- tagV(mkS()), ?n <=> 1\n",
    ));
    assert_eq!(errs.len(), 1, "one refusal: {errs:?}");
    assert_refused_naming(&errs, &["mkS.return"], "the call's mismatch");
}

// ── S2's second half: the introducer (060.1 §9 items 1–2) ────────────────────────────────────

/// `tag` over the two instances, its type parameter declared with no guard (§9 measurement 1).
const TAG: &str = "  rule tag[T](?x: Wrap[T = T]) :- holder(h: ?x)\n";

/// AN INTRODUCER NEEDS NO GUARD (§9 item 1): `rule tag[T](?x: Wrap[T = T]) :- holder(h: ?x)` —
/// §9's measurement 1, refused until §9 by WI-582 ("has no bounding guard") — declares the type
/// parameter `T` and nothing else, in the sigil-free spelling too. Each citation fixes it by its
/// bracket, and the column's check keeps the other instance out: `tag[T = Int64]` answers
/// `wrap(1)` alone, `tag[T = Colour]` `wrap(red)` alone, as a rule-body goal and as a query. An
/// introducer no column's type names is refused, as the type of no head column; an equation's
/// keeps WI-582's refusal, its variable read through a guard's spec.
#[test]
fn an_introducer_needs_no_guard() {
    let ns = "dapcn.s2.intro";
    let src = program(
        ns,
        &format!(
            "{TAG}  rule atInt(?x: Wrap[Int64]) :- tag[T = Int64](?x)\n  rule atColour(?x: Wrap[Colour]) :- tag[T = Colour](?x)\n  \
             rule free[T](x: Wrap[T = T]) :- holder(h: x)\n  rule freeInt(?x: Wrap[Int64]) :- free[T = Int64](?x)\n"
        ),
    );
    let mut kb = load_kb_with(&src);
    for (rule, value) in [("atInt", "1"), ("atColour", "red"), ("freeInt", "1")] {
        let rows = query_unary(&mut kb, &format!("{ns}.{rule}"));
        assert_eq!(rows.len(), 1, "{rule}: one instance, got {rows:?}");
        assert!(rows[0].1, "{rule}: definite");
        let printer = anthill_core::persistence::print::TermPrinter::new(&kb);
        let shown = printer.print_value(&rows[0].0);
        assert!(shown.ends_with(&format!("wrap(v: {value})")), "{rule}: {shown}");
    }
    assert_eq!(
        pattern_answer_counts(&mut kb, &format!("{ns}.tag[T = anthill.prelude.Int64]({ns}.Wrap.wrap(v: 1))")),
        (1, 1),
        "a written query at its bracket"
    );
    assert_refused_naming(
        &load_errors_of(&program(ns, "  rule nocol[T](?x) :- holder(h: ?x)\n")),
        &["rule type parameter `T` is the type of no head column"],
        "a parameter no column's type names",
    );
    // The tag trails the equation it governs; written in front, it governed the rule before.
    let errs = load_errors_of(&program(ns, "  rule idW[T](?x: Wrap[T = T]) <=> ?x @[simp]\n"));
    assert_eq!(errs.len(), 1, "the equation's introducer alone: {errs:?}");
    assert_refused_naming(&errs, &["WI-582: rule type-variable `T` has no bounding guard"], "an equation's introducer");
}

/// A RULE'S TYPE PARAMETER IS RIGID IN ITS BODY (§9 item 2), as an enclosing sort's is: the
/// clause holds at every instance of it, so `rule pinned[T](?x: Wrap[T = T]) :- ?x <=> wrap(v:
/// 5)` — a body that makes `T` an `Int64` — is refused, naming the parameter. Read as a variable
/// of the clause's own, the body bound it and the rule loaded.
#[test]
fn a_rules_type_parameter_is_rigid_in_its_body() {
    let ns = "dapcn.s2.rigid";
    let errs = load_errors_of(&program(ns, "  rule pinned[T](?x: Wrap[T = T]) :- ?x <=> wrap(v: 5)\n"));
    assert_eq!(errs.len(), 1, "one refusal: {errs:?}");
    assert_refused_naming(&errs, &["pinned.T (rule-type-parameter)", "expected T, got Int64"], "the body's `Int64`");
}

/// EACH CITATION FIXES A RULE'S TYPE PARAMETER, OR IS REFUSED NAMING THE BRACKET (§9 item 2): by
/// its bracket (`tag[T = Int64](?x)`, `tag[T = Int64]()` in an operation body), its argument
/// (`tag(wrap(1))`), the type it is expected at (a `let`'s annotation). `tag(?x)`, `tag.takeN(5)`
/// and the query `tag(?x)` fix none: each is refused, "nothing fixes `tag`'s type parameter `T`
/// … write it in the bracket, `tag[T = …](…)`" — a column whose whole type is the parameter
/// (`rule g[A](?a: A)`) too. The first half held no relation that declares a parameter, and
/// each loaded, its `T` read off the value.
#[test]
fn each_citation_fixes_a_rules_type_parameter_or_is_refused() {
    let ns = "dapcn.s2.fixes";
    let fixed = program(
        ns,
        &format!(
            "{TAG}  rule viaBracket(?n) :- tag[T = Int64](?x), ?n <=> 1\n  \
             rule viaArg(?n) :- tag(wrap(1)), ?n <=> 1\n  \
             operation opBracket() -> Int64 effects {{Error}} = tag[T = Int64]().takeN(5).length()\n  \
             operation opExpected() -> Int64 effects {{Error}} =\n    \
             let r: Relation[T = (x: Wrap[T = Int64]), E = {{Error}}] = tag\n    \
             r.takeN(5).length()\n"
        ),
    );
    for rule in ["viaBracket", "viaArg"] {
        assert_eq!(ints(&fixed, &format!("{ns}.{rule}")), [1], "{rule}");
    }
    for op in ["opBracket", "opExpected"] {
        assert_eq!(int(&fixed, &format!("{ns}.{op}")), 1, "{op}: the `Int64` instance alone");
    }
    let names = ["nothing fixes `tag`'s type parameter `T`", "`tag[T = …](…)`"];
    assert_refused_naming(
        &load_errors_of(&program(ns, &format!("{TAG}  rule viaNone(?n) :- tag(?x), ?n <=> 1\n"))),
        &names,
        "a goal",
    );
    assert_refused_naming(
        &load_errors_of(&program(
            ns,
            &format!("{TAG}  operation bare() -> Int64 effects {{Error}} = tag.takeN(5).length()\n"),
        )),
        &names,
        "an operation body's citation",
    );
    let mut kb = load_kb_with(&program(ns, TAG));
    assert_refused_naming(&query_pattern_refusals(&mut kb, &format!("{ns}.tag(?x)")), &names, "a query");
    assert_refused_naming(
        &load_errors_of(&program(
            ns,
            "  fact anyV(1)\n  fact anyV(\"a\")\n  rule whole[A](?a: A) :- anthill.reflect.SortDomain[A], anyV(?a)\n  \
             rule viaWhole(?n) :- whole(?a), ?n <=> 1\n",
        )),
        &["`SortDomain` at `whole`'s `A`", "the goal puts it at a type nothing fixes"],
        "a column whose whole type is the parameter",
    );
}

/// A PARAMETER A GUARD BOUNDS IS ITS REQUIREMENT'S: the routing reads a citation's bracket on it,
/// fixes it or refuses (060.1 §1, §8.10). Beside one no guard bounds, only that one is held to
/// item 2: `mix[T = Int64](5, ?x)` loads, `5` fixing the guarded `A`; `mix(5, ?x)` is refused for
/// `T` alone.
#[test]
fn a_guarded_parameter_is_its_requirements() {
    let ns = "dapcn.s2.mixed";
    let base = "  import anthill.prelude.{PartialEq}\n  \
                rule mix[A, T](?a: A, ?x: Wrap[T = T]) :- PartialEq[T = A], holder(h: ?x)\n";
    let src = program(ns, &format!("{base}  rule viaMix(?n) :- mix[T = Int64](5, ?x), ?n <=> 1\n"));
    assert_eq!(ints(&src, &format!("{ns}.viaMix")), [1]);
    let errs = load_errors_of(&program(ns, &format!("{base}  rule viaNone(?n) :- mix(5, ?x), ?n <=> 1\n")));
    assert_eq!(errs.len(), 1, "one refusal: {errs:?}");
    assert_refused_naming(&errs, &["nothing fixes `mix`'s type parameter `T`"], "`T` alone");
}

// ── Found by the review of the second half (2026-12-02) ─────────────────────────────────────

/// THE SIGIL-FREE SPELLING IS ONE PARAMETER FORM WITH THE SIGIL ONE (§9 item 1, kernel-language
/// §5.3): `a: A` over the rule's own `[A]` is the column `?a: A`, so `g` and `gs` answer alike, and
/// `whole[A](a: A)` names `A` in its column. Before, `a` was a label over the constant `A`: `g`
/// loaded as a dead clause and `whole` was refused as naming `A` in no column.
#[test]
fn a_sigil_free_column_is_the_rules_type_parameter() {
    let ns = "dapcn.s2.sigilfree";
    let src = program(
        ns,
        "  fact pair(1, [1])\n  fact pair(\"a\", [\"a\"])\n  \
         rule g[A](a: A, ?l: List[T = A]) :- anthill.reflect.SortDomain[A], pair(a, ?l)\n  \
         rule gs[A](?a: A, ?l: List[T = A]) :- anthill.reflect.SortDomain[A], pair(?a, ?l)\n  \
         fact anyV(1)\n  fact anyV(\"a\")\n  rule whole[A](a: A) :- anthill.reflect.SortDomain[A], anyV(a)\n",
    );
    let mut kb = load_kb_with(&src);
    for rel in ["g", "gs"] {
        let at = format!("{ns}.{rel}[A = anthill.prelude.Int64](?a, ?l)");
        assert_eq!(pattern_answer_counts(&mut kb, &at), (1, 1), "{at}");
    }
    let at = format!("{ns}.whole[A = anthill.prelude.Int64](?a)");
    assert_eq!(pattern_answer_counts(&mut kb, &at), (1, 1), "{at}");
}

/// A RULE'S INTRODUCERS ARE ITS OWN: a constraint written after `tag[T]` reads no `T` of `tag`'s —
/// refused as an unresolved name, as written before it — and one after a guarded introducer is
/// refused so too. Before, the loader kept the last rule's introducers: the first constraint
/// loaded, and the second panicked ("the provider dictionary belongs to the rule frame").
#[test]
fn a_rules_introducers_are_its_own() {
    let ns = "dapcn.s2.leak";
    let errs = load_errors_of(&program(
        ns,
        &format!(
            "{TAG}  rule isStr(?x: Wrap[T = String]) :- holder(h: ?x)\n  \
             constraint c: false :- tagV(?x: Wrap[T = T]), isStr(?x)\n"
        ),
    ));
    assert_refused_naming(&errs, &["unresolved name 'T'"], "the constraint's `T`");
    let errs = load_errors_of(&program(
        ns,
        "  import anthill.prelude.{PartialEq}\n  \
         rule g[A](?x: Wrap[T = A]) :- PartialEq[T = A], holder(h: ?x)\n  \
         constraint c: false :- tagV(?x: Wrap[T = A])\n",
    ));
    assert_refused_naming(&errs, &["unresolved name 'A'"], "after a guarded introducer");
}

/// A `===` LAW'S INTRODUCER IS AN EQUATION'S (WI-582): no citation of the law fixes it, so one no
/// guard bounds is refused, once, and declares nothing on the kernel's `struct_eq`. Before, it
/// loaded with `T` declared there, and two such laws refused each other's parameter lists.
#[test]
fn a_laws_introducer_keeps_wi582s_refusal() {
    let ns = "dapcn.s2.law";
    let errs = load_errors_of(&program(ns, "  rule g[T](?x: Wrap[T = T]) === ?x :- holder(h: ?x)\n"));
    assert_eq!(errs.len(), 1, "one refusal: {errs:?}");
    assert_refused_naming(&errs, &["WI-582", "no bounding guard", "`===` law"], "the law's `T`");
    let errs = load_errors_of(&program(
        ns,
        "  fact src([1, 2], 7)\n  rule g[T](?x: Wrap[T = T]) === ?x :- holder(h: ?x)\n  \
         rule h[U](?y: List[T = U]) === ?y :- src(?y, 7)\n",
    ));
    assert_eq!(errs.len(), 2, "each law's introducer, and no parameter list: {errs:?}");
}

/// A NAME THE LOADER REPORTED IS NO PANIC OF THE TYPER'S: a body lambda over an unresolved type,
/// in a relation cited with a bracket, is refused as the unresolved name — guarded or not. Before,
/// the citation's typing rebuilt the name as a type and panicked ("a type's entity-carried child is
/// no type").
#[test]
fn an_unresolved_type_in_a_body_lambda_is_reported() {
    let ns = "dapcn.s2.lambda";
    for guard in ["", "PartialEq[T = T], "] {
        let errs = load_errors_of(&program(
            ns,
            &format!(
                "  import anthill.prelude.{{PartialEq}}\n  \
                 rule lam2[T](?x: Wrap[T = T], ?f) :- {guard}holder(h: ?x), ?f <=> lambda (y: Bogus) -> wrap(v: y)\n  \
                 rule useL2(?f) :- lam2[T = Int64](?x, ?f)\n"
            ),
        ));
        assert_refused_naming(&errs, &["unresolved name 'Bogus'"], guard);
    }
}

/// A GOAL'S BRACKET READS THE CLAUSE'S OWN TYPE PARAMETER as an operation body's call reads its own
/// `T` (§9 item 2): `tag[T = T](?)` cites `tag` at the clause's `T`, rigid there — `hasAt[T = Int64]`
/// answers the `Int64` wrap, `hasAt[T = String]` none — and an argument the bracket puts at it that
/// the body makes an `Int64` is refused. Before, the bracket was refused with a guarded parameter's
/// reason, and the goal again as fixing nothing.
#[test]
fn a_goals_bracket_reads_the_clauses_own_parameter() {
    let ns = "dapcn.s2.ownbracket";
    let src = program(
        ns,
        &format!(
            "{TAG}  rule hasAt[T](?w: Wrap[T = T]) :- holder(h: ?w), tag[T = T](?)\n  \
             rule nested[U](?x: Wrap[T = List[T = U]]) :- tag[T = List[T = U]](?x)\n"
        ),
    );
    let mut kb = load_kb_with(&src);
    for (at, count) in [("anthill.prelude.Int64", 1), ("anthill.prelude.String", 0)] {
        let goal = format!("{ns}.hasAt[T = {at}](?w)");
        assert_eq!(pattern_answer_counts(&mut kb, &goal), (count, count), "{goal}");
    }
    let errs = load_errors_of(&program(
        ns,
        &format!("{TAG}  rule bad[T](?w: Wrap[T = T]) :- holder(h: ?w), tag[T = T](?y), ?y <=> wrap(v: 5)\n"),
    ));
    assert_eq!(errs.len(), 1, "one refusal: {errs:?}");
    assert_refused_naming(&errs, &["expected Wrap[T = T], got Wrap[T = Int64]"], "the body's `Int64`");
}

/// The `Conv` spec of two parameters, and `Meters`'s provision of it at `String`.
const CONV: &str = "  sort Conv\n    sort A = ?\n    sort B = ?\n    operation conv(a: A, b: B) -> Int64\n  end\n  \
                    sort Meters\n    entity m(v: Int64)\n    provides Conv[A = Meters, B = String]\n    \
                    operation conv(a: Meters, b: String) -> Int64 = 7\n  end\n  import NS.Meters.{m}\n";

/// A PARAMETER A GUARD NAMES AT AN ELEMENT IS THE GUARD'S (060.1 §8.7), and rigid in the body as
/// every guarded parameter is since 077 S3.4 (kernel-language §5.3): `toS`, whose body makes `?u` a
/// `String`, is refused, "expected U, got String" — under S2 `U` was left to the requirement's
/// routing and `toS` answered 7. `toN`, which reads `?u` at `U`, answers 7 cited at `"km"`. Before
/// S2, `U` was read as a parameter no guard bounds: `toS` was refused, and the open citation twice.
/// FAILS with the guarded parameter flexible in the body (measured 2026-12-05): `toS` loads.
///
/// 077 S3.5e (question 9 (a), user 2026-12-09: "Fixed by provision") — a citation that fixes the
/// guard's carrier fixes its element by the carrier's provision: `Meters` provides `Conv[A =
/// Meters, B = String]`, so `toN(m(v: 3), ?u, ?r)` puts `U` at `String`. `go2` loads, and answers 7
/// on the condition that `?u` is a `String`, which `String`'s domain does not generate. A column the
/// goal puts at another type is refused once, by its misfit: `go3`'s `5`. Before S3.5e this row
/// asserted `go2` refused, once, by the routing: "fix no type at the guard's elements".
/// FAILS with the guard's elements not met (MG): `go2` is refused by the routing, as before. FAILS
/// with the routing's refusal not held back for a goal the typing refused (UB): `go3` is refused
/// twice, by its misfit and by the routing's "no provider answers" (MEASURED 2026-12-09).
#[test]
fn a_guards_element_parameter_is_its_requirements() {
    let ns = "dapcn.s2.element";
    assert_refused_naming(
        &load_errors_of(&program(
            ns,
            &format!(
                "{CONV}  rule toS[X, U](?x: X, ?u: U, ?r) :- Conv[A = X, B = U], ?u <=> \"km\", Conv.conv(?x, ?u, ?r)\n"
            ),
        )),
        &["type mismatch in toS.U (rule-type-parameter): expected U, got String"],
        "a body that fixes the element's parameter",
    );
    let to_n = "  rule toN[X, U](?x: X, ?u: U, ?r: Int64) :- Conv[A = X, B = U], Conv.conv(?x, ?u, ?r)\n";
    let src = program(ns, &format!("{CONV}{to_n}  rule go(?r: Int64) :- toN(m(v: 3), \"km\", ?r)\n"));
    assert_eq!(ints(&src, &format!("{ns}.go")), [7]);
    let mut kb = load_kb_with(&program(ns, &format!("{CONV}{to_n}  rule go2(?r: Int64) :- toN(m(v: 3), ?u, ?r)\n")));
    let rows = query_unary(&mut kb, &format!("{ns}.go2"));
    assert!(
        matches!(rows.as_slice(), [(v, false)] if crate::common::scalar_int(&kb, v) == Some(7)),
        "`go2`: 7, on the condition that `?u` is a `String`: {rows:?}",
    );
    let errs = load_errors_of(&program(ns, &format!("{CONV}{to_n}  rule go3(?r: Int64) :- toN(m(v: 3), 5, ?r)\n")));
    assert_eq!(errs.len(), 1, "one refusal: {errs:?}");
    assert_refused_naming(
        &errs,
        &["type mismatch in toN._2 (rule-column): expected String, got Int64"],
        "the column the provision puts at `String`",
    );
}

/// WHETHER A GUARD BOUNDS A PARAMETER IS READ OFF EVERY CLAUSE THAT DECLARES IT (§8.4): `p[E]`, one
/// clause guarding `E` and one not, is the routing's in either order — the query `p[E = Int64](?x)`
/// answers the `Int64` wrap, and `p(?x)` is refused once. Before, the first declaring clause decided,
/// and the two orders gave a refusal and an answer, one refusal and two. The guarded clause writes
/// `SortDomain[T = E]` beside its `PartialEq`: its goal over `holder`'s facts selects them at `E`,
/// and a column under another guard reads no `SortDomain` of its own there (077 S3.3), so without
/// it the goal is refused (S3.4, 060.1 §9 item 6).
#[test]
fn guardedness_is_read_off_every_clause() {
    let ns = "dapcn.s2.order";
    let open = "  rule p[E](?x: Wrap[T = E]) :- holder(h: ?x)\n";
    let guarded = "  rule p[E](?x: Wrap[T = E]) :- PartialEq[T = E], SortDomain[T = E], holder(h: ?x)\n";
    for (first, second) in [(open, guarded), (guarded, open)] {
        let clauses = format!("  import anthill.prelude.{{PartialEq}}\n  import anthill.reflect.SortDomain\n{first}{second}");
        let mut kb = load_kb_with(&program(ns, &clauses));
        let goal = format!("{ns}.p[E = anthill.prelude.Int64](?x)");
        assert_eq!(pattern_answer_counts(&mut kb, &goal), (1, 1), "{goal}, {first}");
        let errs = load_errors_of(&program(ns, &format!("{clauses}  rule viaNone(?n) :- p(?x), ?n <=> 1\n")));
        assert_eq!(errs.len(), 1, "one refusal, {first}: {errs:?}");
    }
}

/// A PARAMETER STAYS THE RELATION'S BESIDE A CLAUSE THAT DECLARES NONE (§8.4's base case): `tag[T]`
/// beside `tag(?x: Wrap[T = Int64]) :- ?x <=> wrap(v: 7)` is cited by its bracket — `tag[T = Int64]`
/// answers both `Int64` wraps, `tag[T = String]` is refused as that clause fixes `T`, `tag(?x)` as
/// fixing nothing; `lenE[E = Int64](?l)` beside a base at `List` loads, and beside one
/// that writes no type is refused since WI-20261221-KRBX3 S2 (060 §4, a new variable); and `mix(5, ?l)`, whose `T` a
/// base case leaves open, is refused though a guard bounds `mix`'s `A`. Before, the parameter was
/// generalized away: the bracket was refused as fixing nothing, and `mix(5, ?l)` loaded and answered
/// at two types.
#[test]
fn a_parameter_beside_a_clause_that_declares_none_is_kept() {
    let ns = "dapcn.s2.basecase";
    let src = program(ns, &format!("{TAG}  rule tag(?x: Wrap[T = Int64]) :- ?x <=> wrap(v: 7)\n"));
    let mut kb = load_kb_with(&src);
    assert_eq!(pattern_answer_counts(&mut kb, &format!("{ns}.tag[T = anthill.prelude.Int64](?x)")), (2, 2));
    assert_refused_naming(
        &query_pattern_refusals(&mut kb, &format!("{ns}.tag[T = anthill.prelude.String](?x)")),
        &["the bracket binds `T` to String", "fixes it to Int64"],
        "a bracket the base case does not admit",
    );
    assert_refused_naming(
        &query_pattern_refusals(&mut kb, &format!("{ns}.tag(?x)")),
        &["nothing fixes `tag`'s type parameter `T`"],
        "no bracket",
    );
    let based = |base: &str| {
        program(
            ns,
            &format!(
                "  import anthill.prelude.List.{{cons}}\n  \
                 rule lenE({base}) :- ?l <=> nil()\n  rule lenE[E](?l: List[T = E]) :- ?l <=> cons(?h, ?t), lenE(?t)\n  \
                 rule viaBr(?n) :- lenE[E = Int64](?l), ?n <=> 1\n"
            ),
        )
    };
    load_kb_with(&based("?l: List"));
    let errs = load_errors_of(&based("?l"));
    assert!(errs.iter().any(|e| e.contains("comes from `lenE`, whose column has no written type")), "a base with no type: {errs:?}");
    let errs = load_errors_of(&program(
        ns,
        "  import anthill.prelude.{PartialEq}\n  import anthill.prelude.List.{cons}\n  \
         rule mix[A, T](?a: A, ?l: List[T = Wrap[T = T]]) :- PartialEq[T = A], ?l <=> cons(?h, ?t), holder(h: ?h)\n  \
         rule mix(?a, ?l) :- ?l <=> nil(), ?a <=> 0\n  rule viaNone(?n) :- mix(5, ?l), ?n <=> 1\n",
    ));
    assert_refused_naming(&errs, &["nothing fixes `mix`'s type parameter `T`"], "the routed relation's `T`");
}

/// ONE FAULT AT A BRACKET IS REFUSED ONCE: an argument the bracket of a parameter no guard bounds
/// does not admit is the clause typing's, a key that names nothing the bracket's own, and a bracket
/// on a relation that declares nothing the unread bracket's. Before, each was refused twice — the
/// routing's argument check, "write it in the bracket" beside the key, "nothing fixes its `T`"
/// beside the unread bracket.
#[test]
fn a_bracket_fault_is_refused_once() {
    let ns = "dapcn.s2.once";
    for (body, names) in [
        ("tag[T = Int64](?x), ?x <=> wrap(v: \"s\")", &["expected Wrap[T = Int64], got Wrap[T = String]"][..]),
        ("tag[Bogus = Int64](?x)", &["unknown type-param 'Bogus'"][..]),
        ("tagV[T = Int64](?x)", &["no type-parameter list"][..]),
    ] {
        let errs = load_errors_of(&program(ns, &format!("{TAG}  rule viaBr(?n) :- {body}, ?n <=> 1\n")));
        assert_eq!(errs.len(), 1, "{body}: one refusal: {errs:?}");
        assert_refused_naming(&errs, names, body);
    }
}

/// A CITATION BY A LABEL THAT NAMES SOME OF A RELATION'S CLAUSES IS REFUSED (WI-714's divergence):
/// the citation runs every clause of the relation, so it would be typed over some and answered by
/// all. A label every clause carries is cited as the relation is. Before, `l1[T = String]()` over
/// two labelled clauses answered both facts — neither a `String` — and `l3()` typed `x` as the
/// `Int64` of its own clause and failed at run time on the other's `String`.
#[test]
fn a_label_naming_part_of_a_relation_is_refused() {
    let ns = "dapcn.s2.partlabel";
    for body in [
        "  rule l1: tagY[T](?x: Wrap[T = T]) :- holder(h: ?x)\n  rule l2: tagY[T](?x: Wrap[T = T]) :- holder(h: ?x)\n  \
         operation c() -> Int64 effects {Error} = l1[T = String]().takeN(5).length()\n",
        "  rule l3: pw(?x) :- ?x <=> 1\n  rule l4: pw(?x) :- ?x <=> \"s\"\n  \
         operation c() -> Int64 effects {Error} = l3().takeN(5).length()\n",
    ] {
        let errs = load_errors_of(&program(ns, body));
        assert_refused_naming(&errs, &["the label names 1 of the 2 clauses", "a citation runs every clause"], body);
    }
    let src = program(
        ns,
        "  rule both: tagY[T](?x: Wrap[T = T]) :- holder(h: ?x)\n  rule both: tagY[T](?x: Wrap[T = T]) :- holder(h: ?x)\n  \
         operation c() -> Int64 effects {Error} = both[T = String]().takeN(5).length()\n",
    );
    assert_eq!(int(&src, &format!("{ns}.c")), 0, "a label on every clause: no `String` wrap");
}

/// A GOAL OF THE CLAUSE'S OWN CYCLE IS HELD TO ITS COLUMNS as any goal is: a lambda its column does
/// not take, an argument at another type, and a goal through which the body would fix its rule's
/// rigid parameter are refused. Before, the cycle's goals were read for open columns only, what did
/// not fit dropped: `viaA(?r)` answered `?r = 1` out of a `-> String` operation, and `ping[T]` fixed
/// its `T` to `String` through `pongS`.
#[test]
fn a_cycle_goals_misfit_is_reported() {
    let ns = "dapcn.s2.cyclemisfit";
    let errs = load_errors_of(&program(
        ns,
        "  operation applyE(f: () -> String @ {Error}) -> String effects {Error} = f()\n  \
         rule ceA(?f: () -> String @ {Error}, ?r: String) :- applyE(?f, ?r)\n  \
         rule ceA(?f: () -> String @ {Error}, ?r: String) :- ceB(lambda () -> 1, ?r)\n  \
         rule ceB(?f: () -> String @ {Error}, ?r: String) :- applyE(?f, ?r)\n  \
         rule ceB(?f: () -> String @ {Error}, ?r: String) :- ceA(?f, ?r)\n  \
         rule viaA(?r) :- ceA(lambda () -> \"x\", ?r)\n",
    ));
    assert_refused_naming(&errs, &["ceB._1 (rule-column)", "got () -> Int64"], "the cycle's lambda");
    let errs = load_errors_of(&program(
        ns,
        "  rule ping[T](?x: Wrap[T = T]) :- pongS(?x)\n  rule pongS(?x: Wrap[T = String]) :- holder(h: ?x)\n  \
         rule pongS(?x: Wrap[T = String]) :- ping(?x), holder(h: ?x)\n",
    ));
    assert_refused_naming(&errs, &["ping.T (rule-type-parameter)", "expected T, got String"], "through the cycle");
}

/// A CLAUSE THAT TYPES A COLUMN AT AN INSTANCE DOES NOT CLOSE IT: `tag2`, beside `fact tag2(wrap(v:
/// 7))`, still leaves its `T` open — the join is `Wrap[T = ?]` — and so does `allV` beside its
/// `nil()` base; a goal on either that fixes nothing is refused. `allV`'s is refused for a second
/// thing since WI-20261221-KRBX3 S2: its rules write two types at the column of a new variable
/// (060 §4). Before, the join paired `Wrap`'s
/// `T` by symbol, found the fact's apart from the rule's, and made the column a bare variable,
/// which no goal is held to: both loaded, and `tag2(?x)` answered at two types.
#[test]
fn a_base_clause_at_an_instance_leaves_the_column_open() {
    let ns = "dapcn.s2.instance";
    for (body, says) in [
        ("  rule tag2(?x: Wrap[T = ?t]) :- holder(h: ?x)\n  fact tag2(wrap(v: 7))\n  rule viaNone(?n) :- tag2(?x), ?n <=> 1\n", &["left open at this goal"][..]),
        ("  import anthill.prelude.List.{cons}\n  \
         rule allV[t](?l: List[T = Wrap[T = t]]) :- anthill.reflect.SortDomain[t], ?l <=> cons(?h, ?r), holder(h: ?h), allV(?r)\n  \
         rule allV(?l: List) :- ?l <=> nil()\n  rule viaNone(?n) :- allV(?l), ?n <=> 1\n", &["does not say which rules of `allV` it calls", "the goal puts it at a type nothing fixes"][..]),
    ] {
        let errs = load_errors_of(&program(ns, body));
        assert_eq!(errs.len(), says.len(), "{body}: {errs:?}");
        for says in says {
            assert_refused_naming(&errs, &[says], body);
        }
    }
}

/// AN EXPECTED TYPE THAT A CITATION CONFORMS TO FIXES IT, a wider effect row too: `tag` at
/// `Relation[T = (x: Wrap[T = Int64]), E = {Error, Error[Boom]}]` is `tag` at `Int64`, as an
/// operation's call fixes its type parameters through a wider expected row. Before, the expected
/// type was adopted only where it unified, and the citation was refused as `Wrap[T = ?t]`.
#[test]
fn a_wider_expected_row_fixes_the_citation() {
    let ns = "dapcn.s2.widerrow";
    let src = program(
        ns,
        "  sort Boom\n    entity boom(why: String)\n  end\n  rule tag2(?x: Wrap[T = ?t]) :- holder(h: ?x)\n  \
         operation wider() -> Int64 effects {Error, Error[Boom]} =\n    \
         let r: Relation[T = (x: Wrap[T = Int64]), E = {Error, Error[Boom]}] = tag2\n    \
         r.takeN(5).length()\n",
    );
    assert_eq!(int(&src, &format!("{ns}.wider")), 1, "the `Int64` instance alone");
}

/// THE REFUSAL NAMES THE COLUMN A FREE VARIABLE CARRIES THE OPEN TYPE INTO: `?x <=> wrap(v: []),
/// pairW(?x, ?y)` leaves `pairW`'s `_2` open — `_1`'s argument is a value at every instance of its
/// element, which fixes `_1` and nothing more — as the operation body's citation names `b`. Before,
/// the first column holding the variable was named, `_1`, "not its arguments".
#[test]
fn the_refusal_names_the_free_column() {
    let ns = "dapcn.s2.freecol";
    let errs = load_errors_of(&program(
        ns,
        "  sort StockW\n    entity stockW(w: Wrap)\n  end\n  import NS.StockW.{stockW}\n  \
         fact stockW(w: wrap(v: [1]))\n  fact stockW(w: wrap(v: [\"a\"]))\n  \
         rule pairW(?a: Wrap[T = ?t], ?b: Wrap[T = ?t]) :- stockW(w: ?b)\n  \
         rule viaGoal(?n) :- ?x <=> wrap(v: []), pairW(?x, ?y), ?n <=> 1\n",
    ));
    assert_refused_naming(&errs, &["`pairW`'s column `_2`", "left open at this goal"], "the free column");
}

/// AN ARGUMENT'S UNKNOWN AT A PARAMETER IS HELD AS AN OPEN VARIABLE IS: `pairU([])` leaves `pairU`'s
/// `A` open, refused naming the bracket; `pairAt([])`, whose `A` a guard bounds, is the routing's.
/// Before, the empty list's element was held at any column, the routing's refusal replaced, and
/// the author told to write a type the head writes already.
#[test]
fn an_unknown_at_a_parameter_names_its_bracket() {
    let ns = "dapcn.s2.unknownparam";
    let errs = load_errors_of(&program(
        ns,
        "  rule pairU[A](?l: List[T = A], ?m: List[T = A]) :- ?l <=> ?m\n  \
         operation op() -> Int64 effects {Error} = pairU([]).takeN(1).length()\n",
    ));
    assert_refused_naming(&errs, &["nothing fixes `pairU`'s type parameter `A`"], "the unguarded `A`");
    let errs = load_errors_of(&program(
        ns,
        "  import anthill.prelude.{PartialEq}\n  \
         rule pairAt[A](?l: List[T = A], ?m: List[T = A]) :- PartialEq[T = A], ?l <=> ?m\n  \
         operation op() -> Int64 effects {Error} = pairAt([]).takeN(1).length()\n",
    ));
    assert_eq!(errs.len(), 1, "one refusal: {errs:?}");
    assert_refused_naming(&errs, &["cannot be supplied for the citation"], "the guarded `A`, the routing's");
}

/// A RULE'S TYPE PARAMETER IS NAMED IN A MISFIT as a sort's is: `pinnedD[T](?a: T, ?b: Int64) :- ?a
/// <=> ?b` says "got T". Before, it was shown as `?T`, an unknown nothing fixed.
#[test]
fn a_rules_type_parameter_is_named_in_a_misfit() {
    let ns = "dapcn.s2.named";
    let errs = load_errors_of(&program(ns, "  rule pinnedD[T](?a: T, ?b: Int64) :- ?a <=> ?b\n"));
    assert_refused_naming(&errs, &["expected Int64, got T"], "the parameter by its name");
    assert!(!errs.iter().any(|e| e.contains("?T")), "no `?T`: {errs:?}");
}
