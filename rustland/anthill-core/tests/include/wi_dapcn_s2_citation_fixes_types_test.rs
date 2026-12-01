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
//! NOT HERE (§9's stages and decisions): a goal over a relation of facts (§8.22, S3 decides it
//! with the tree); a column whose whole type is a variable, which no check reads; a sort's named
//! requirement slot (§8.2's refusal); a goal under a negation or in a branch of `|`, which the
//! clause does not commit to; a relation that declares type parameters — the introducer, the
//! goal's own bracket and the parameter rigid in the body are S2's second half, and a
//! requirement's routing refuses a goal that leaves one open; what is read again from a value
//! (`QueryReading::Drained`): the run-time typing of an operation's relation citation, which its
//! load held, a constraint's guard, held where its clause was typed, and a query a program builds
//! at run time (`KB.execute`), which S2 does not refuse at run time (§8.24 is open). The run
//! time's reading off the value is S4's.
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
//! | A — the refusal at a rule goal, a query, a constraint (`refuse_unfixed_relation_goals`) | [`a_rule_goal_that_leaves_a_column_open_is_refused`], [`a_written_query_that_leaves_a_column_open_is_refused`], [`a_constraint_goal_that_leaves_a_column_open_is_refused`], [`a_construction_at_every_instance_of_a_slot_fixes_it`], [`a_receiver_bracket_fixes_the_slot`], [`an_inferred_columns_open_slot_is_fixed_at_each_citation`], [`a_value_at_every_instance_bound_to_a_variable_fixes_the_slot`], [`a_goal_of_the_clauses_own_cycle_is_held_to_it`], [`a_head_of_some_type_fixes_nothing_its_goals_leave_open`], [`the_refusal_names_the_slot_that_is_open`]; `wi_0rrqp…::a_value_whose_element_nothing_fixes_is_refused_at_its_goal`, `…::where_an_argument_fixes_it_the_other_instances_are_dropped`; `wi_kf2sd`'s two CLI rows (measured with the CLI) |
//! | B — the refusal at an operation body's citation (`refuse_unfixed_citation`) | [`an_operation_body_citation_that_leaves_a_column_open_is_refused`], [`a_citation_by_a_rules_label_is_held_to_it`], [`a_free_column_an_arguments_unknown_reaches_is_open`]; `wi_0rrqp…::a_variable_the_citation_leaves_unfixed_is_refused`, `…::the_citation_whole_is_at_the_instance_it_is_expected_at`, `wi_atvc1…::a_citation_through_a_goal_that_leaves_a_parameter_free_is_refused` |
//! | D — a construction at every instance (`note_every_instance_slots`, an empty literal's element) | [`a_construction_at_every_instance_of_a_slot_fixes_it`], [`a_value_at_every_instance_bound_to_a_variable_fixes_the_slot`]; `wi_wf14z…::a_typed_head_admits_a_value_whose_part_its_bound_fixes` |
//! | E — a lambda typed by its body (`LatePosition::LambdaArg`, both sites) | [`a_lambda_in_a_goal_is_typed_by_its_body`], [`a_lambda_at_a_column_is_checked_as_an_argument_is`], [`a_written_querys_lambda_is_held_to_its_column`]; every row of `wi_w2jp7_closure_through_a_head_test` (ten); `wi_r1w5a…::a_pure_function_handed_over_loads` |
//! | F — a goal-form call holding a lambda typed whole (`LatePosition::ResultColumn`) | [`a_call_holding_a_lambda_is_typed_whole`], [`a_call_holding_a_lambda_is_typed_whole_in_any_order`]; the five rows of `wi_9wvt7_bridged_scoped_kb_test`, refused at `loads(?r)` |
//! | G — the goal's receiver bracket read (`rule_goal_columns_at_goal`) | [`a_receiver_bracket_fixes_the_slot`], [`a_goal_on_the_clauses_own_sort_stands_at_its_instance`], [`a_constraint_guard_is_decided_as_its_clause_was_typed`]; `wi_z2p21…::an_argument_at_a_column_typed_with_it_fixes_it` |
//! | H — a construction read through its sort's provision (`constrain_constructed`) | [`a_construction_meets_a_spec_through_its_provision`]; `wi_0rrqp…::a_variable_passed_to_a_spec_operation_gets_no_bound`, `wi_wf14z…::a_projection_in_a_result_is_read_off_the_argument` |
//! | I — the expected type read where the relation opens no sort parameter (`settle_citation_type`) | [`an_operation_body_citation_that_leaves_a_column_open_is_refused`], [`a_citation_is_refused_for_what_is_wrong_once`]; `wi_0rrqp…::a_column_a_rule_goal_types_is_read_at_its_type`, `…::a_variable_the_citation_leaves_unfixed_is_refused`, `…::the_citation_whole_is_at_the_instance_it_is_expected_at`, `…::two_clauses_that_take_a_sort_apart_are_one_relation` |
//! | J — a bare citation's argument hinted with its parameter's type (`nested_call_arg_hint`) | [`an_operation_body_citation_that_leaves_a_column_open_is_refused`]; `wi_0rrqp…::the_citation_whole_is_at_the_instance_it_is_expected_at` |
//! | K — what is read again from a value refused as a written query (`QueryReading::Drained`) | [`a_constraint_guard_is_decided_as_its_clause_was_typed`]; `wi_0rrqp…::a_bound_at_the_callers_parameter_is_checked_through_its_domain_only` |
//! | L — a relation of facts refused as any other (`relation_of_facts`) | S1's seven open-fact rows: `wi1096…::a_longer_literal_and_an_empty_literal_both_decide`, `wi1099…` (two), `wi_cbrd2_bracket_built_dictionary_test` (two), `wi_fdj0e…::a_clause_headed_by_a_type_application_is_refused`, `wi_jb6rs…::a_constructors_bracket_binds_its_sorts_parameters` |
//! | M — a name's clauses read by head functor alone, a label naming none (`relation_of_facts`) | [`a_citation_by_a_rules_label_is_held_to_it`] |
//! | N — a goal on the clause's own sort read at an instance of its own (`at_the_clause_instance`) | [`a_goal_on_the_clauses_own_sort_stands_at_its_instance`]; `wi_atvc1…::a_citation_through_a_goal_that_leaves_a_parameter_free_is_refused` (its `counted`) |
//! | O — a bracket's variables read off the clause's frame and rigids (`in_the_clause_terms`) | [`a_goal_on_the_clauses_own_sort_stands_at_its_instance`] |
//! | P — a relation that declares type parameters held to §9 item 2 | [`a_goal_on_a_relation_with_declared_parameters_is_the_second_halfs`]; `wi_cbrd2_no_typed_caller_test::a_composed_dictionary_answers_a_list_and_refuses_an_open_element` |
//! | Q — a variable a `<=>` makes a value of read as at its construction's slot (`defined_by_a_value`) | [`a_value_at_every_instance_bound_to_a_variable_fixes_the_slot`] |
//! | R — a lambda at a column unified, not checked by conformance (`settle_lambda_arg`) | [`a_lambda_at_a_column_is_checked_as_an_argument_is`] |
//! | S — a lambda's position read unwalked, its row met at a column alone (`settle_lambda_arg`) | [`a_lambda_in_a_collection_is_typed_by_its_body`] |
//! | U — a lambda-holding call read at its declared result at once (`settle_typed_position`'s `last`) | [`a_call_holding_a_lambda_is_typed_whole_in_any_order`] |
//! | V — the unfixed refusal beside an expected type that does not fit (`ExpectedRead::Refused`) | [`a_citation_is_refused_for_what_is_wrong_once`] |
//! | W — the unfixed refusal beside a refused bracket (`refused_bracket_sites`) | [`a_citation_is_refused_for_what_is_wrong_once`] |
//! | X — a constraint's guard read as a written query (`KnowledgeBase::check_guards`) | [`a_constraint_guard_is_decided_as_its_clause_was_typed`] |
//! | Y — a query's typed variables not read into the goals' typing (`seed_typed_query_variables`) | [`a_typed_query_variable_fixes_its_column`] |
//! | Z — a goal of the clause's own cycle held to nothing (`refuse_unfixed_cycle_goals`) | [`a_goal_of_the_clauses_own_cycle_is_held_to_it`] |
//! | a — a head column of some type, an entity's head, read as fixing its variables (`head_reached`) | [`a_head_of_some_type_fixes_nothing_its_goals_leave_open`] |
//! | b — a written query's lambda misfit dropped (`settle_copied_positions`) | [`a_written_querys_lambda_is_held_to_its_column`] |
//! | c — an argument's unknown at a free column not counted (`refuse_unfixed_citation`) | [`a_free_column_an_arguments_unknown_reaches_is_open`] |
//! | d — a goal refused for an argument refused again as open (`refuse_unfixed_relation_goals`) | [`a_goal_refused_for_its_argument_is_refused_once`], [`a_lambda_at_a_column_is_checked_as_an_argument_is`] (its one refusal) |
//!
//! PASS EITHER WAY, BY DESIGN: [`a_goal_over_a_relation_of_facts_is_left_to_s3`] (its relation is
//! one of facts, under L too: no clause of its own leaves it open), and
//! [`a_drained_citation_is_not_refused_again`] under K — its goal rides the citation's marker,
//! which carries the dictionary its load built and which no query typing reads; the drain K
//! refuses is a goal riding none, the 0RRQP row's at a caller's own parameter.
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
        "  rule viaHead(?x) :- tagV(?x)\n  \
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
/// refused at the goal. A goal its argument fixes is decided against the facts: `no ?w:
/// tagV(wrap(v: 7)) -: true` loads and holds — there is no `wrap(v: 7)` — and its twin at
/// `wrap(v: 1)`, which there is, is violated. (A labelled `false :- …` denial is stored and never
/// evaluated, WI-20261023-76KZN, so it could say nothing of the second half.)
#[test]
fn a_constraint_goal_that_leaves_a_column_open_is_refused() {
    let ns = "dapcn.s2.constraint";
    assert_refused_naming(
        &load_errors_of(&program(ns, "  constraint openOne: false :- tagV(?x)\n")),
        &["`tagV`'s column `_1`", "left open at this goal"],
        "a constraint's goal",
    );
    load_kb_with(&program(ns, "  constraint noSeven: no ?w: tagV(wrap(v: 7)) -: true\n"));
    assert_refused_naming(
        &load_errors_of(&program(ns, "  constraint noOne: no ?w: tagV(wrap(v: 1)) -: true\n")),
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
/// fixes its call's `T`. `err(error: ?x)` writes a variable at `E` and fixes nothing.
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
    let src = program(
        ns,
        &format!(
            "{base}  rule viaOk(?n) :- n2(ok(value: \"s\")), ?n <=> 1\n  \
             rule viaEmpty(?n) :- lst([]), ?n <=> 1\n  \
             rule viaNil(?n) :- lst(nil), ?n <=> 1\n"
        ),
    );
    for rule in ["viaOk", "viaEmpty", "viaNil"] {
        assert_eq!(ints(&src, &format!("{ns}.{rule}")), [1], "{rule}");
    }
    let mut kb = load_kb_with(&src);
    assert_eq!(
        pattern_answer_counts(&mut kb, &format!("{ns}.n2(anthill.prelude.Result.ok(value: \"s\"))")),
        (1, 1),
        "a written query"
    );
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
         rule dict2(?x, ?r) :- Bag.first(?x, ?r)\n  \
         rule viaDict(?r) :- dict2(intBag(n: 1), ?r)\nend\n"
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
                rule cc(?f, ?r) :- applyThunk(?f, ?r)\n";
    let mut kb = load_kb_with(&program(ns, &format!("{base}  rule viaLambda(?r) :- cc(lambda () -> \"x\", ?r)\n")));
    let rows = query_unary(&mut kb, &format!("{ns}.viaLambda"));
    assert!(
        matches!(rows.as_slice(), [(Value::Str(s), true)] if s == "x"),
        "one definite `\"x\"`, got {rows:?}"
    );
    assert_refused_naming(
        &load_errors_of(&program(ns, &format!("{base}  rule wrongLambda(?r) :- cc(lambda () -> 1, ?r)\n"))),
        &["cc._1", "Int64"],
        "a lambda whose result is no `String`",
    );
}

/// AN UNTYPED COLUMN'S INFERRED TYPE IS THE RULE'S SIGNATURE, its open slot a type parameter
/// fixed at each citation (060.1 §8.21): `rule mkL(?l) :- emptyL(?l)` over `emptyL[T]() -> List[T =
/// T]` is at `List[T = ?]`, so `mkL(?l)` with an `?l` of its own is refused naming `T`, as `mk()`
/// over `mk[T]() -> List[T = T]` is with nothing to fix `T`; the column's type written is the repair.
#[test]
fn an_inferred_columns_open_slot_is_fixed_at_each_citation() {
    let ns = "dapcn.s2.inferred";
    let base = "  operation emptyL[T]() -> List[T = T] = List.empty()\n  rule mkL(?l) :- emptyL(?l)\n";
    assert_refused_naming(
        &load_errors_of(&program(ns, &format!("{base}  rule viaMkL(?n) :- mkL(?l), ?n <=> 1\n"))),
        &["`mkL`'s column `_1`", "List[T = ?", "its `T`"],
        "the inferred column's open slot",
    );
    let src = program(
        ns,
        &format!(
            "{base}  rule mkLT(?l: List[T = Int64]) :- emptyL(?l)\n  \
             rule viaMkLT(?n) :- mkLT(?l), ?n <=> 1\n"
        ),
    );
    assert_eq!(ints(&src, &format!("{ns}.viaMkLT")), [1]);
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
         rule mk(?r) :- Error.reify(lambda () -> mayBoom(), ?r)\n  \
         rule viaMk(?n) :- mk(?r), ?n <=> 1\n",
    );
    assert_eq!(ints(&src, &format!("{ns}.viaMk")), [1]);
}

/// THE GOAL'S RECEIVER BRACKET FIXES THE SORT'S PARAMETER in the cited relation's columns:
/// `Box[T = Int64].held(?b)` loads and answers the one `Int64` box; `Box.held(?b)` is refused.
#[test]
fn a_receiver_bracket_fixes_the_slot() {
    let ns = "dapcn.s2.recv";
    let base = "  sort Box[T]\n    entity box(v: T)\n    rule held(?b: Self) :- stock(b: ?b)\n  end\n  \
                entity stock(b: Box)\n  fact stock(b: Box.box(v: 1))\n  fact stock(b: Box.box(v: \"a\"))\n";
    assert_refused_naming(
        &load_errors_of(&program(ns, &format!("{base}  rule viaNone(?n) :- Box.held(?b), ?n <=> 1\n"))),
        &["`held`'s column `_1`", "its `T`"],
        "no bracket",
    );
    let src = program(ns, &format!("{base}  rule viaBracket(?n) :- Box[T = Int64].held(?b), ?n <=> 1\n"));
    assert_eq!(ints(&src, &format!("{ns}.viaBracket")), [1]);
}

/// PASSES EITHER WAY, BY DESIGN: A GOAL OVER A RELATION OF FACTS IS LEFT TO S3 (060.1 §8.22): a
/// relation of facts has its type parameter only from S3, which selects its facts by type and
/// decides §8.13 there. `holder(h: ?x)` with `?x` the clause's own loads, and reads both facts.
#[test]
fn a_goal_over_a_relation_of_facts_is_left_to_s3() {
    let ns = "dapcn.s2.facts";
    let mut kb = load_kb_with(&program(ns, "  rule anyH(?v) :- holder(h: ?x), ?x <=> wrap(v: ?v)\n"));
    let rows = query_unary(&mut kb, &format!("{ns}.anyH"));
    assert_eq!(rows.len(), 2, "both facts, at either instance: {rows:?}");
}

/// A RELATION AN OPERATION BODY CITES IS DRAINED AT RUN TIME, its goals lowered from values:
/// `tag3(e)` arrives as `tag3([], ?x)`, which leaves `?t` open as written, but the citation was
/// held to §9 at load, where `e`'s type fixed it (`QueryReading::Drained`). PASSES EITHER WAY, BY
/// DESIGN (the module's back-out K): this goal rides its citation's marker, which no query typing
/// reads.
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
/// the clause's `U`; under a head's bound at `T` the bracket's `T` is the bound's. Each loads and
/// answers. The first cut read the bracket into the relation's own variable before opening the
/// columns, which renamed what the bracket wrote: each was refused as leaving `T` open, and
/// `Box[T = List[T = T]].held(?b)` bound the variable to a type holding itself — the load
/// overflowed the stack.
#[test]
fn a_goal_on_the_clauses_own_sort_stands_at_its_instance() {
    let ns = "dapcn.s2.own";
    let src = program(
        ns,
        "  sort Box[T]\n    entity box(v: T)\n    rule held(?b: Self) :- stock(b: ?b)\n    \
         rule bare(?n) :- held(?b), ?n <=> 1\n    \
         rule own(?n) :- Box[T = T].held(?b), ?n <=> 1\n    \
         rule nested(?n) :- Box[T = List[T = T]].held(?b), ?n <=> 1\n    \
         rule bound(?b: Box[T = T]) :- Box[T = T].held(?b)\n  end\n  \
         sort Outer[U]\n    entity outer(u: U)\n    rule other(?n) :- Box[T = U].held(?b), ?n <=> 1\n  end\n  \
         entity stock(b: Box)\n  fact stock(b: Box.box(v: 1))\n  fact stock(b: Box.box(v: \"a\"))\n  \
         rule top(?b) :- Box[T = Int64].bound(?b)\n",
    );
    for rule in ["Box.bare", "Box.own", "Box.nested", "Outer.other"] {
        let answers = ints(&src, &format!("{ns}.{rule}"));
        assert!(!answers.is_empty() && answers.iter().all(|n| *n == 1), "{rule}: {answers:?}");
    }
    let mut kb = load_kb_with(&src);
    assert_eq!(
        pattern_answer_counts(&mut kb, &format!("{ns}.top({ns}.Box.box(v: 1))")),
        (1, 1),
        "the bound's `T`, fixed at `Int64` by the citation"
    );
    assert_eq!(
        pattern_answer_counts(&mut kb, &format!("{ns}.top({ns}.Box.box(v: \"a\"))")),
        (0, 0),
        "no `String` box at `Int64`"
    );
}

/// A GOAL ON A RELATION THAT DECLARES TYPE PARAMETERS IS §9's SECOND HALF'S (the introducer, the
/// goal's own bracket, the parameter rigid in the body): `lenAt[A = Int64](?l)` loads and answers,
/// as it did before §9, and `lenAt(?l)` is refused once, by the requirement's routing, which names
/// the bracket to write. The first cut refused the first as leaving `A` open, reading no goal's
/// own bracket, and added its refusal beside the routing's at the second.
#[test]
fn a_goal_on_a_relation_with_declared_parameters_is_the_second_halfs() {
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
/// variable that holds the construction as holding a value at its slot, and refused each. A
/// variable whose value is the relation's answer still holds one: `twoLists(?y, [])` with `?y` the
/// clause's own, and `cons(head: ?h, tail: nil)`'s `?h`, are refused.
#[test]
fn a_value_at_every_instance_bound_to_a_variable_fixes_the_slot() {
    let ns = "dapcn.s2.bound";
    let base = "  rule n2(?r: Result[T = String, E = ?e]) :- true\n  \
                rule lst(?l: List[T = ?e]) :- true\n  \
                rule twoLists(?a: List[T = ?e], ?b: List[T = ?e]) :- true\n";
    let src = program(
        ns,
        &format!(
            "{base}  rule viaEmpty(?n) :- ?l <=> [], lst(?l), ?n <=> 1\n  \
             rule viaOk(?n) :- ?o <=> ok(value: \"s\"), n2(?o), ?n <=> 1\n  \
             rule viaAlias(?n) :- ?l <=> [], ?m <=> ?l, lst(?m), ?n <=> 1\n"
        ),
    );
    for rule in ["viaEmpty", "viaOk", "viaAlias"] {
        assert_eq!(ints(&src, &format!("{ns}.{rule}")), [1], "{rule}");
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
         rule ce(?f, ?r) :- applyE(?f, ?r)\n  \
         rule viaClosed(?r) :- ce(lambda () -> \"x\", ?r)\n  \
         operation applyER[Rho](f: () -> String @ {Error, Rho}) -> String effects {Error, Rho} = f()\n  \
         rule cer(?f, ?r) :- applyER(?f, ?r)\n  \
         rule viaOpen(?r) :- cer(lambda () -> \"y\", ?r)\n  \
         operation firstOf(f: () -> Stream[T = Int64, E = {}]) -> Int64 = 1\n  \
         rule cf(?f, ?r) :- firstOf(?f, ?r)\n  \
         rule viaList(?r) :- cf(lambda () -> [1, 2], ?r)\n",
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
         rule cer(?f, ?r) :- applyER(?f, ?r)\n  \
         rule wrong(?r) :- cer(lambda () -> 1, ?r)\n",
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
         rule firstOf(?fs, ?r) :- ?fs <=> [?f], applyAny(?f, ?r)\n  \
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
         rule first(?r) :- Error.reify(lambda () -> mayBoom(?p.v), ?r), ?p <=> ?w.i, ?w <=> outer(i: inner(v: 5))\n  \
         rule last(?r) :- ?w <=> outer(i: inner(v: 5)), ?p <=> ?w.i, Error.reify(lambda () -> mayBoom(?p.v), ?r)\n  \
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
        "  rule tagP(?x, ?n: Int64) :- holder(h: ?x), ?n <=> 1\n  \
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

/// A CONSTRAINT IS HELD TO §9 WHERE ITS `⊥ :- …` CLAUSE IS TYPED, and its guard, read again from the
/// constraint's value when the facts are checked, is not refused again (`QueryReading::Drained`):
/// the guard's form has lost what fixed its goals — a `forall`'s body read under `not`, a receiver
/// bracket, a variable's written type. Each constraint here is decided against the facts: the
/// first is violated (`wrap(red)` is no `Int64`'s), the others hold. The first cut read the guard
/// as a written query, and refused each at `0..0`. (The guard reads `?w` without its written type
/// — a `forall` over `tagV(?w: Wrap[T = Int64]) -: isInt(?w)` is decided over both wraps, and
/// violated — which is the guard's reading before §9, not changed here; `-: true` keeps this row
/// on what S2 refused.)
#[test]
fn a_constraint_guard_is_decided_as_its_clause_was_typed() {
    let ns = "dapcn.s2.guard";
    let base = "  rule isInt(?x: Wrap[T = Int64]) :- holder(h: ?x)\n";
    let errs = load_errors_of(&program(ns, &format!("{base}  constraint qq: forall ?x: tagV(?x) -: isInt(?x)\n")));
    assert_refused_naming(&errs, &["integrity constraint", "qq", "violated"], "the `forall`, decided");
    load_kb_with(&program(ns, "  constraint typed: forall ?w: tagV(?w: Wrap[T = Int64]) -: true\n"));
    load_kb_with(&program(
        ns,
        "  sort Box[T]\n    entity box(v: T)\n    rule held(?b: Self) :- stock(b: ?b)\n  end\n  \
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
    for (at, value) in [("anthill.prelude.Int64", "1"), (&format!("{ns}.Colour") as &str, &format!("{ns}.Colour.red") as &str)] {
        let typed = format!("{ns}.tagV(?x: {ns}.Wrap[T = {at}])");
        assert_eq!(query_pattern_refusals(&mut kb, &typed), Vec::<String>::new(), "{typed}");
        assert_eq!(pattern_answer_counts(&mut kb, &typed), (1, 1), "{typed}");
        let _ = value;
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
        "  operation applyThunk(f: () -> String) -> String = f()\n  rule cc2(?f, ?r) :- applyThunk(?f, ?r)\n",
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

/// THE CLAUSE'S OWN CITATION FIXES WHAT ITS HEAD REACHES ONLY WHERE A CITATION READS THE HEAD'S
/// COLUMN AT A TYPE: beside `rule mix(?x) :- ?x <=> 5`, `mix`'s column is of some type — its
/// clauses give it types with no join — which a citation reads no type at, so `rule mix(?x) :-
/// tagV(?x)` is refused at its goal, as it is without the second clause. The first cut took the
/// head's variable as fixed whatever the column, and `mix(?y)` answered both instances of `Wrap`.
#[test]
fn a_head_of_some_type_fixes_nothing_its_goals_leave_open() {
    let ns = "dapcn.s2.some";
    let errs = load_errors_of(&program(
        ns,
        "  rule mix(?x) :- tagV(?x)\n  rule mix(?x) :- ?x <=> 5\n",
    ));
    assert_refused_naming(&errs, &["`tagV`'s column `_1`", "left open at this goal"], "the goal under a column of some type");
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
         rule cc(?f, ?r) :- applyThunk(?f, ?r)\n  \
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
