//! WI-20261127-DAPCN with WI-20261127-V69PS — 077 S3.4: A RELATION OF FACTS IS SELECTED BY TYPE
//! (proposal 060.1 §9 items 4 and 6, §8.13, §8.16, §8.17;
//! `docs/design/077-s3-domains-by-head-and-typed-facts.md`, S3.4).
//!
//! A relation of facts whose column types leave a slot open is PARAMETRIZED: an entity's facts are
//! at their sort's parameters, a bare relation's at its columns' open slots. Each fact is filed in
//! the tree under its type, one step after its arity; a slot the fact leaves open is filed as a
//! variable there, and the fact answers at every instance (§8.17). A goal over such a relation
//! writes the type its clause fixes:
//!
//!   * a CONCRETE type, written in the receiver bracket (`Holder[E = Int64].holder(h: ?w)`) or by
//!     an argument, a typed head column or another goal of the clause;
//!   * at a rule's TYPE PARAMETER, the type its `SortDomain` dictionary names when the goal runs —
//!     a written guard's, or the parameter read S3.3 gave a typed column;
//!   * a slot the clause holds at every instance (§8.20), the wildcard.
//!
//! A goal at a rule's parameter no `SortDomain` reaches is refused at load, naming the guard (§9
//! item 6). A goal that fixes no type is refused at load, naming the receiver bracket (§8.13), and
//! so is a query (§8.15). The search's telemetry counts the clauses a goal selecting by type was
//! matched against (`ResolveStats::candidates_at_type`).
//!
//! A relation with a rule among its clauses is no relation of facts: its clauses are filed with no
//! type, and a goal on it is matched against every head, as before.
//!
//! BACK-OUTS, measured at these rows (2026-12-05; one build, a switch per mechanism, removed
//! after; the design doc's "S3.4 — built" has the table). Each fails the rows named. None fails
//! another row of this file, or of wi1096, wi1099, 0rrqp, cbrd2, fdj0e, jb6rs, cr6gd or the other
//! dapcn files, but [R] unscoped, under which nothing loads.
//!
//!   * [F] no fact filed with a type: `tag`, `heldAt` at `String`, `intH`, the open facts'
//!     counts, and the §8.13 row's bracketed query (it met both facts).
//!   * [K] the goal's type not passed to the search: the same rows.
//!   * [D] a `SortDomain` dictionary in a key read as the wildcard: `tag`'s count, `heldAt` at
//!     `String` (it holds), `bagColour`'s count. The bag rows' answers pass: the column's own
//!     check (S3.3) drops a value of another type.
//!   * [P] a fact's own variable filed as the placeholder its type is read as, not open: `dv`.
//!   * [A] a type written as data typed as its own sort in a fact's key: `gbox`.
//!   * [J] a type written as data joined as a construction in a relation's column: no row here;
//!     fdj0e's `a_clause_headed_by_a_type_application_is_refused` and jb6rs's
//!     `a_constructors_bracket_binds_its_sorts_parameters` trip the key's debug assertion.
//!   * [8] no §8.13 refusal: `anyH` and the query load.
//!   * [6] no §9 item 6 refusal: the unguarded `bare` loads.
//!   * [B] a call's receiver bracket not read by the clause's walk: `sizes` is refused, and
//!     `sizesOf(5, ?n)` loads; cbrd2's `a_bracket_writing_every_parameter_is_the_typers` and
//!     `a_bracketed_call_reads_no_value` are refused.
//!   * [R] a relation with a rule among its clauses read as one of facts: the stdlib does not
//!     load (`effect_map_entry` and `list_contains`, facts beside a recursive rule, have their
//!     goals refused by §8.13). Scoped to this file's namespace: `prAny` is refused.
//!   * [W] a relation's columns read off the routed body, not the clause as written: the query
//!     `intH(?r)` is refused, its column `Wrap[T = ?_]` (the goal's bracket rides on its marker).
//!
//! The rows that load a program of their own (`sizes`, `prAny`) keep it out of the shared one: a
//! back-out that refuses it would otherwise fail every row.
//!
//! BACK-OUTS OF THE PARITY with an operation (the last two rows; kernel-language §5.3). Measured
//! 2026-12-05 over all of `wi_tests` at opt-level 2, one switch at a time, removed after. Each
//! fails the rows named and no other.
//!
//!   * [G1] a guarded type parameter flexible in the body. Here `pinG` and `pinN` load, and
//!     `emptiesAt` is refused by §8.13. A body that fixes the parameter loads in wi1040's
//!     `a_carrier_only_a_later_goal_binds_is_refused_at_load`, 3tfwv's
//!     `a_guarded_goal_with_an_unbound_argument_is_refused`, dapcn s2's
//!     `a_guards_element_parameter_is_its_requirements` and yfd7f's
//!     `the_type_the_check_established_is_the_evidence`.
//!   * [G2] a guard's variables not quantified: dapcn s3's
//!     `a_guards_and_an_equations_bound_variables_are_quantified` (its `?e` is free).
//!   * [N] a clause holding a call the loader built through a named guard read as woven, and not
//!     typed: `pinN` loads.
//!   * [S] a guard not counted as a supplier of its spec: wi642's
//!     `declared_in_body_requires_loads_clean` is refused, "nothing provides `…Relatable`".
//!   * [L] measured before the user decided an equation's parameter is rigid too (below): an
//!     equation's and a `===` head's introducer held rigid failed wi1090's
//!     `a_bodied_struct_eq_head_keeps_its_type_var_introducer` ("expected t, got Int64") and
//!     8j8ng's `a_laws_goal_is_passed_the_laws_instances` ("expected A, got Int64"). Both rows
//!     were rewritten when it was built.
//!   * [E] an equation's and a `===` head's parameter flexible in its condition, as before that
//!     decision: wi1090's `a_bodied_struct_eq_head_keeps_its_type_var_introducer` (its pinned
//!     `===` head loads) and 8j8ng's `a_laws_parameter_its_condition_fixes_is_refused` (the law
//!     loads).
//!   * [M] a clause with a written requirement never taken for woven at a later load: here
//!     `a_guarded_clause_is_not_typed_again_at_a_later_load`, and 13 rows of other files that load
//!     again over a woven clause (p7vp4's `a_woven_clause_survives_a_second_load_phase`, wf14z's
//!     `a_later_load_reads_a_woven_call_as_its_call`, 9bkz4, 4zrtg, 0rrqp, atvc1, cbrd2, a3nnd,
//!     qpc89, sqzpq).
//!   * [B] an equation's and a `===` head's bound variables flexible in its condition, as before
//!     the user decided they are rigid where the caller passes the value the bound types:
//!     8j8ng's `a_laws_bound_variable_its_condition_fixes_is_refused`, wi1090's
//!     `a_struct_eq_heads_bound_variable_its_condition_fixes_is_refused` and dapcn s3's
//!     `a_guards_and_an_equations_bound_variables_are_quantified` (each law loads).
//!   * [Lf] every variable of an equation's head read as the caller's, a right side's too: 8j8ng's
//!     `a_variable_only_on_a_laws_right_side_is_its_conditions` ("type mismatch in pick.?t").
//!   * [I] an introducer WI-582 refused on a `===` law quantified, its variable not marked: dapcn
//!     s2's `a_laws_introducer_keeps_wi582s_refusal` (a third report, "h.?U").
//!   * [D] the resolver's rewrite declining on a bound whose variable the match left unfilled, as
//!     before: 8j8ng's right-side row and wi_8rjk8's `a_bound_the_guard_fills_waits_for_the_guard`
//!     and `the_bound_that_waited_rewrites_an_occurrence_goal` (the law never fires). [R] that
//!     bound not read again on the guard's witness, and [T] the typer at load delaying it too: the
//!     two wi_8rjk8 rows alone.
//!   * [W] an equation's written right side keeping `?x: T` as its mark: wi_8rjk8's
//!     `the_bound_that_waited_rewrites_an_occurrence_goal` (`wrap(v: typed_var(42))`) and
//!     `a_typed_variable_on_both_sides_is_its_variable_in_the_rewrite` (its load refused).
//!     [B], [Lf], [I], [D], [R] and [T] measured 2026-12-05 over all of `wi_tests`, at opt-level 2;
//!     [D], [R], [T] and [W] again after the review's fix.
//!   * [Q] an earlier load's clause left with its citation markers when a later load files its
//!     relation's facts again (`retype_readers_of_refiled_relations`): here
//!     `a_later_load_that_opens_a_slot_types_an_earlier_goal_again` and
//!     `a_later_load_that_leaves_an_earlier_goal_open_is_refused_as_one_load_is`, and nothing
//!     else of `wi_tests` (measured 2026-12-05, opt-level 2).
//!   * [V1] no refusal of a later load over a clause its own load elaborated
//!     (`refuse_elaborated_reader`): `a_later_load_that_files_again_the_facts_a_woven_clause_selects_is_refused`
//!     and `…_a_paired_clause_selects_is_refused`. Each later load is accepted, and its reader
//!     answers nothing (probed).
//!   * [V2] that refusal made where the later load leaves the relation filed with no key too
//!     (`Refiled::by_type` not read): `a_later_load_that_makes_a_relation_one_of_no_type_loads_over_a_woven_clause`.
//!   * [V3] the refusal raised by the refused load alone, not recorded on the knowledge base
//!     (`report_stale_fact_selections` reading this run's records): the woven row, whose load
//!     after the refused one is accepted.
//!     [V1], [V2] and [V3] fail the rows named and nothing else of `wi_tests` (measured
//!     2026-12-05, opt-level 2, one switch at a time, removed after).
//!
//! The other rows rewritten for the parity pass under every switch, by design. They leave the
//! parameter to the citation, which holds with the rigidity and without it.

use anthill_core::kb::load::LoadOptions;
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::KnowledgeBase;

use crate::common::{
    assert_refused_naming, expect_loaded, load_errors_of, load_in_a_later_call, load_kb_with,
    query_pattern_refusals, query_pattern_term, shown_rows,
};

/// The program; `extra` is written at its end, in its namespace.
fn program(extra: &str) -> String {
    format!(
        r#"
namespace s34
  import anthill.prelude.{{Int64, String, List, Option, FiniteCollection}}
  import anthill.prelude.Option.{{some}}
  import anthill.reflect.SortDomain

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
  import s34.Colour.{{red}}
  import s34.Wrap.{{wrap}}
  import s34.Holder.{{holder}}

  -- An entity's facts at two instances of `Holder`.
  fact holder(h: wrap(1))
  fact holder(h: wrap(red))

  -- At a typed column's parameter: the type its parameter read names (S3.3).
  rule tag[T](?x: Wrap[T = T]) :- holder(h: ?x)
  rule tagInt(?x) :- tag[T = Int64](?x)
  rule tagColour(?x) :- tag[T = Colour](?x)

  -- At a written guard: the type its dictionary names.
  rule heldAt[T]() :- SortDomain[T = T], Holder[E = T].holder(h: ?w)
  rule heldInt(1) :- heldAt[T = Int64]()
  rule heldString(1) :- heldAt[T = String]()

  -- At a concrete type, through the receiver bracket.
  rule intH(?w) :- Holder[E = Int64].holder(h: ?w)

  -- Facts open at the parameter answer at every instance.
  sort Bag[E]
    entity bag(items: List[T = E])
  end
  import s34.Bag.{{bag}}
  fact bag(items: [])
  fact bag(items: [1])
  fact bag(items: ["a"])
  rule bagAt[T](?i: List[T = T]) :- SortDomain[T = T], Bag[E = T].bag(items: ?i)
  rule bagInt(?i) :- bagAt[T = Int64](?i)
  rule bagString(?i) :- bagAt[T = String](?i)
  rule bagColour(?i) :- bagAt[T = Colour](?i)

  -- A bare relation of facts, at its column's open slot: `List[T = ?]`.
  fact empties([])
  fact empties([1])
  rule emptiesInt(?x: List[T = Int64]) :- empties(?x)
  rule emptiesString(?x: List[T = String]) :- empties(?x)

  -- A fact's own variable is at every instance.
  rule dv(some(?d), ?d) :- true
  rule dvString(?o) :- dv(some("a"), ?o)
  rule dvInt(?o) :- dv(some(1), ?o)

  -- A type written as data is a value of `Type`.
  sort Box[V]
    entity box(v: V)
  end
  sort Gen[T]
    entity gbox(v: T, n: Int64)
  end
  import s34.Gen.{{gbox}}
  fact gbox(v: Box[V = Int64], n: 4)
  fact gbox(v: 7, n: 5)
  rule boxN(?n) :- gbox(v: Box[V = Int64], n: ?n)
  rule sevenN(?n) :- gbox(v: 7, n: ?n)

{extra}end
"#
    )
}

/// The rendered answers of the unary relation `qn`, sorted, each with whether it is definite.
fn rows(kb: &mut KnowledgeBase, qn: &str) -> Vec<(String, bool)> {
    let mut rows = shown_rows(kb, &format!("s34.{qn}"));
    rows.sort();
    rows
}

/// Definite answers, rendered and sorted.
fn definite(answers: &[&str]) -> Vec<(String, bool)> {
    let mut rows: Vec<(String, bool)> = answers.iter().map(|a| (a.to_string(), true)).collect();
    rows.sort();
    rows
}

/// The clauses the goals that selected a relation's facts by type were matched against, in the
/// search of `qn(?r)`.
fn candidates_at_type(kb: &mut KnowledgeBase, qn: &str) -> u64 {
    let goal = query_pattern_term(kb, &format!("s34.{qn}(?r)"));
    kb.resolve_typed_with_stats(&goal, &ResolveConfig::default()).1.candidates_at_type
}

/// `tag[T = Int64]` opens `wrap(1)` alone, where the column's check opened both facts: the goal
/// in `tag` is at `T`, and `tag`'s typed column passes `T`'s `SortDomain` (S3.3), which names the
/// type the goal selects by when it runs.
#[test]
fn a_goal_at_a_typed_columns_parameter_opens_the_facts_at_its_type() {
    let mut kb = load_kb_with(&program(""));
    assert_eq!(rows(&mut kb, "tagInt"), definite(&["wrap(v: 1)"]));
    assert_eq!(candidates_at_type(&mut kb, "tagInt"), 1, "`wrap(red)` is not matched");
    assert_eq!(rows(&mut kb, "tagColour"), definite(&["wrap(v: red)"]));
    assert_eq!(candidates_at_type(&mut kb, "tagColour"), 1, "`wrap(1)` is not matched");
}

/// §9 item 6: `heldAt[T]` (the design's `some[T]`) holds at `Int64` and not at `String`, its
/// guard's dictionary naming the type its goal selects by. Without the guard it is refused, naming
/// it.
#[test]
fn a_guard_names_the_type_its_goal_selects_by() {
    let mut kb = load_kb_with(&program(""));
    assert_eq!(rows(&mut kb, "heldInt"), definite(&["1"]));
    assert_eq!(rows(&mut kb, "heldString"), Vec::new(), "no `holder` fact is at `String`");
    assert_refused_naming(
        &load_errors_of(&program("  rule bare[T]() :- Holder[E = T].holder(h: ?w)\n")),
        &["bare.body", "the clause holds no `SortDomain` there", "`:- SortDomain[T = T]`"],
        "a goal at a parameter no `SortDomain` reaches",
    );
}

/// A bracket at a concrete type selects the facts filed there.
#[test]
fn a_receiver_bracket_at_a_concrete_type_selects() {
    let mut kb = load_kb_with(&program(""));
    assert_eq!(rows(&mut kb, "intH"), definite(&["wrap(v: 1)"]));
    assert_eq!(candidates_at_type(&mut kb, "intH"), 1, "`wrap(red)` is not matched");
}

/// A fact that leaves its type's parameter open is filed open, and answers at every instance:
/// `bag(items: [])` at `Int64`, `String` and `Colour`, the others at their own. A bare relation's
/// too: `empties([])` at `String`, where `empties([1])` is not.
#[test]
fn an_open_fact_answers_at_every_instance() {
    let mut kb = load_kb_with(&program(""));
    assert_eq!(rows(&mut kb, "bagInt"), definite(&["[1]", "nil"]));
    assert_eq!(rows(&mut kb, "bagString"), definite(&["[\"a\"]", "nil"]));
    assert_eq!(rows(&mut kb, "bagColour"), definite(&["nil"]));
    assert_eq!(candidates_at_type(&mut kb, "bagColour"), 1, "`bag(items: [1])` and `bag(items: [\"a\"])` are not matched");
    assert_eq!(rows(&mut kb, "emptiesInt"), definite(&["[1]", "nil"]));
    assert_eq!(rows(&mut kb, "emptiesString"), definite(&["nil"]));
    assert_eq!(candidates_at_type(&mut kb, "emptiesString"), 1, "`empties([1])` is not matched");
}

/// A fact's own variable is typed "not known" where its head is read, and is open in its key:
/// `dv(some(?d), ?d)` answers at `String` and at `Int64`.
#[test]
fn a_facts_own_variable_is_at_every_instance() {
    let mut kb = load_kb_with(&program(""));
    assert_eq!(rows(&mut kb, "dvString"), definite(&["\"a\""]));
    assert_eq!(rows(&mut kb, "dvInt"), definite(&["1"]));
}

/// A type written as data is a value of `Type` (proposal 055 §2) in a fact's key as in its goal:
/// `gbox(v: Box[V = Int64], n: 4)` is at `Gen[T = Type]`, and `gbox(v: 7, n: 5)` at `Int64`.
#[test]
fn a_type_written_as_data_is_filed_at_type() {
    let mut kb = load_kb_with(&program(""));
    assert_eq!(rows(&mut kb, "boxN"), definite(&["4"]));
    assert_eq!(rows(&mut kb, "sevenN"), definite(&["5"]));
}

/// §8.13: a goal that fixes no type is refused, naming the receiver bracket — in a rule body and
/// in a query. A bare relation's goal is refused too, naming the argument's type. The bracketed
/// query is the control.
#[test]
fn a_goal_that_fixes_no_type_is_refused_naming_the_bracket() {
    assert_refused_naming(
        &load_errors_of(&program("  rule anyH(?v) :- holder(h: ?x), ?x <=> wrap(v: ?v)\n")),
        &["this goal over `holder`'s facts leaves its type open", "`Holder[E = …].holder(…)`"],
        "`anyH`",
    );
    let mut kb = load_kb_with(&program(""));
    assert_refused_naming(
        &query_pattern_refusals(&mut kb, "s34.Holder.holder(h: ?x)"),
        &["this goal over `holder`'s facts leaves its type open", "`Holder[E = …].holder(…)`"],
        "the query `holder(h: ?x)`",
    );
    // A bare relation's goal has no bracket to name: the refusal names the argument's type.
    let bare = ["this goal over `empties`'s facts leaves the type of its column `_1` open", "give the argument there a type"];
    assert_refused_naming(&load_errors_of(&program("  rule anyE() :- empties(?x)\n")), &bare, "`anyE`");
    assert_refused_naming(&query_pattern_refusals(&mut kb, "s34.empties(?x)"), &bare, "the query `empties(?x)`");
    let bracketed = "s34.Holder[E = anthill.prelude.Int64].holder(h: ?x)";
    assert_eq!(query_pattern_refusals(&mut kb, bracketed), Vec::<String>::new());
    let goal = query_pattern_term(&mut kb, bracketed);
    assert_eq!(kb.resolve_typed(&goal, &ResolveConfig::default()).len(), 1, "`wrap(1)` alone");
}

/// A call's receiver bracket types its arguments in the clause, so it fixes a goal over facts:
/// `FiniteCollection[C = List[T = Int64]].size(?x, ?n)` puts `?x` at `List[T = Int64]`, and
/// `empties(?x)` selects at `Int64`. And a relation's column the bracket types is held to it: `5`
/// is refused where `sizesOf`'s `?x` is a list.
#[test]
fn a_receiver_bracket_fixes_a_goal_over_facts() {
    let mut kb = load_kb_with(&program(
        "  rule sizes(?n) :- empties(?x), FiniteCollection[C = List[T = Int64]].size(?x, ?n)\n",
    ));
    assert_eq!(rows(&mut kb, "sizes"), definite(&["0", "1"]));
    assert_refused_naming(
        &load_errors_of(&program(
            "  rule sizesOf(?x, ?n) :- FiniteCollection[C = List[T = Int64]].size(?x, ?n)\n  \
             rule five(?n) :- sizesOf(5, ?n)\n",
        )),
        &["type mismatch in sizesOf._1 (rule-column): expected List[T = Int64], got Int64"],
        "`sizesOf(5, ?n)`",
    );
}

/// A relation with a rule among its clauses is no relation of facts: `pr(h: ?x)` fixes no type
/// and is not refused, and is matched against every head. `prAny`'s own column is left at `E`,
/// which its citation fixes: a query writes it (077 S3.5c), and each type keeps its own answer —
/// the fact's at `Int64`, the rule's at `Colour`.
#[test]
fn a_relation_with_a_rule_is_matched_at_every_type() {
    let mut kb = load_kb_with(&program(
        "  sort Pr[E]\n    entity pr(h: Wrap[T = E])\n  end\n  import s34.Pr.{pr}\n  \
         fact pr(h: wrap(1))\n  rule pr(h: ?x) :- ?x <=> wrap(v: red)\n  rule prAny(?x) :- pr(h: ?x)\n",
    ));
    for (at, row) in [("anthill.prelude.Int64", "wrap(v: 1)"), ("s34.Colour", "wrap(v: red)")] {
        assert_eq!(
            crate::common::shown_pattern_rows(&mut kb, &format!("s34.prAny(?r: s34.Wrap[T = {at}])")),
            definite(&[row]),
            "at `{at}`",
        );
    }
}

/// The spec of the parity rows below, a provider, and a fact of its values.
const DESC: &str = "  sort Desc\n    sort T = ?\n    operation describe(x: T) -> Int64\n  end\n  \
                    sort Leaf\n    import anthill.prelude.Int64\n    entity leaf\n    provides Desc[T = Leaf]\n    \
                    operation describe(x: Leaf) -> Int64 = 7\n  end\n  import s34.Leaf.{leaf}\n  fact seeds(leaf())\n";

/// A RULE IS HELD TO WHAT AN OPERATION IS HELD TO (the user, 2026-12-05; kernel-language §5.3): a
/// guarded type parameter is rigid in the body, as an operation's is under its `requires`, so a
/// body that fixes it is refused as the operation's is — `pinG`, whose `seeds(?x)` fixes `A` at
/// `Leaf`, beside `pinOp`, whose `Leaf.describe(x)` does. So is `pinN`, its guard under a name and
/// its call through the name: a call the loader builds woven, which no run of the typer read before.
/// The clauses that leave `A` to their citation answer there, `okG(leaf())` and `okN(leaf())` 7.
///
/// FAILS with a guarded parameter flexible in the body (077 S3.4's rigidity backed out, [G1]):
/// `pinG` and `pinN` load. FAILS with every clause holding a woven call read as typed (the loader's
/// named call skipped as before, [N]): `pinN` loads. The operation's refusal and the answers pass
/// either way.
#[test]
fn a_guarded_parameter_is_rigid_in_the_body_as_an_operations_is() {
    for (what, extra, message) in [
        (
            "a guard",
            "  rule pinG[A](?x: A, ?r) :- Desc[T = A], seeds(?x), Desc.describe(?x, ?r)\n",
            "type mismatch in pinG.A (rule-type-parameter): expected A, got Leaf",
        ),
        (
            "a named guard",
            "  rule pinN[A](?x: A, ?r) :- require d: Desc[T = A], seeds(?x), d.describe(?x, ?r)\n",
            "type mismatch in pinN.A (rule-type-parameter): expected A, got Leaf",
        ),
        (
            "the operation",
            "  operation pinOp[A](x: A) -> Int64 requires Desc[T = A] = Leaf.describe(x)\n",
            "type mismatch in describe.x (op-arg): expected Leaf, got ?A",
        ),
    ] {
        let errs = load_errors_of(&program(&format!("{DESC}{extra}")));
        assert_eq!(errs.len(), 1, "{what}: one refusal: {errs:#?}");
        assert!(errs[0].contains(message), "{what}: {errs:#?}");
    }
    let mut kb = load_kb_with(&program(&format!(
        "{DESC}  rule okG[A](?x: A, ?r) :- Desc[T = A], Desc.describe(?x, ?r)\n  \
         rule okN[A](?x: A, ?r) :- require d: Desc[T = A], d.describe(?x, ?r)\n  \
         operation okOp[A](x: A) -> Int64 requires Desc[T = A] = Desc.describe(x)\n  \
         rule viaG(?r) :- okG(leaf(), ?r)\n  rule viaN(?r) :- okN(leaf(), ?r)\n"
    )));
    assert_eq!(rows(&mut kb, "viaG"), definite(&["7"]));
    assert_eq!(rows(&mut kb, "viaN"), definite(&["7"]));
}

/// A GUARDED PARAMETER'S FACTS ARE SELECTED AT IT: `emptiesAt[E](?x: List[T = E]) :- SortDomain[T =
/// E], empties(?x)` reads `empties`'s facts at the `E` its citation fixes, `[1]` and `nil` at
/// `Int64` and `nil` at `String`. FAILS with a guarded parameter flexible in the body ([G1]):
/// refused by §8.13, the body's goal binding the guarded `E`'s variable and the key reading it in no
/// term of the clause.
#[test]
fn a_guarded_parameters_facts_are_selected_at_it() {
    let mut kb = load_kb_with(&program(
        "  rule emptiesAt[E](?x: List[T = E]) :- SortDomain[T = E], empties(?x)\n  \
         rule emptiesAtInt(?x) :- emptiesAt[E = Int64](?x)\n  \
         rule emptiesAtString(?x) :- emptiesAt[E = String](?x)\n",
    ));
    assert_eq!(rows(&mut kb, "emptiesAtInt"), definite(&["[1]", "nil"]));
    assert_eq!(rows(&mut kb, "emptiesAtString"), definite(&["nil"]));
}

/// A GUARDED CLAUSE IS TYPED ONCE, BEFORE ITS WEAVE. A later load types every body no seal holds,
/// and a woven body is not one the typer reads: the read of a guard's dictionary that the weave
/// prepends to every clause with a written requirement says the clause was typed
/// (`typing::rules`'s `body_was_woven`). So `okG` and `okN`, loaded again under a later load, are
/// left as their weave left them, and answer 7 as before. FAILS with that read not taken for the
/// mark ([M] below, measured 2026-12-05): the later load refuses both, "type mismatch in okG.A
/// (rule-type-parameter): expected A, got ?", as it refuses 13 rows of other files.
#[test]
fn a_guarded_clause_is_not_typed_again_at_a_later_load() {
    let mut kb = load_kb_with(&program(&format!(
        "{DESC}  rule okG[A](?x: A, ?r) :- Desc[T = A], Desc.describe(?x, ?r)\n  \
         rule okN[A](?x: A, ?r) :- require d: Desc[T = A], d.describe(?x, ?r)\n  \
         rule viaG(?r) :- okG(leaf(), ?r)\n  rule viaN(?r) :- okN(leaf(), ?r)\n"
    )));
    expect_loaded(load_in_a_later_call(
        &mut kb,
        "namespace s34.later\n  fact laterOne(1)\nend\n",
        LoadOptions::default(),
    ));
    assert_eq!(rows(&mut kb, "viaG"), definite(&["7"]));
    assert_eq!(rows(&mut kb, "viaN"), definite(&["7"]));
}

/// The first load of the later-load rows: `kv`'s first column is `[1]` in every fact, so its one
/// open slot is the second column's `T`. `extra` is written at its end.
fn reslot_first(extra: &str) -> String {
    format!(
        "\nnamespace s34.reslot\n  import anthill.prelude.{{Int64, String, List}}\n\n  \
         fact kv([1], [])\n  fact kv([1], [\"a\"])\n  \
         rule kvBoth(?b: List[T = String]) :- kv([1], ?b)\n{extra}end\n"
    )
}

/// The later load: `[]` in `kv`'s first column opens that column's `T`, a second slot.
const RESLOT_LATER: &str = "namespace s34.reslot\n  fact kv([], [\"b\"])\nend\n";

/// A LATER LOAD THAT OPENS A SLOT OF AN EARLIER RELATION TYPES ITS EARLIER GOALS AGAIN (Q2 of the
/// S3.4 review). The later load files `kv`'s facts again, under two slots. `kvBoth`'s goal was
/// keyed at one slot by the first load, so its key matched no fact, and it answered nothing; one
/// load of both answers `nil` and `["a"]`. Its citation marker is taken off, and the rule sweep
/// types it again at `kv`'s slots as they are now.
///
/// FAILS with the markers left on (`retype_readers_of_refiled_relations`): `kvBoth` answers
/// nothing after the later load. The answers before it pass either way, by design: they are the
/// control that the fixture answers at all.
#[test]
fn a_later_load_that_opens_a_slot_types_an_earlier_goal_again() {
    let mut kb = load_kb_with(&reslot_first(""));
    assert_eq!(rows(&mut kb, "reslot.kvBoth"), definite(&["[\"a\"]", "nil"]));
    expect_loaded(load_in_a_later_call(&mut kb, RESLOT_LATER, LoadOptions::default()));
    assert_eq!(rows(&mut kb, "reslot.kvBoth"), definite(&["[\"a\"]", "nil"]));
}

/// A LATER LOAD THAT LEAVES AN EARLIER GOAL'S TYPE OPEN IS REFUSED AS ONE LOAD OF BOTH IS (§8.13).
/// `kvSecond`'s goal fixes the second column's `T` and nothing of the first. That was all of
/// `kv`'s slots in the first load, and is not once the later one opens the first column's. Typed
/// again, the goal is refused, with the error one load of both sources gives, at the same place.
///
/// FAILS with the markers left on (`retype_readers_of_refiled_relations`): the later load is
/// accepted, and `kvSecond` answers nothing.
#[test]
fn a_later_load_that_leaves_an_earlier_goal_open_is_refused_as_one_load_is() {
    let second = "  rule kvSecond(?b: List[T = String]) :- kv(?a, ?b)\n";
    let mut kb = load_kb_with(&reslot_first(second));
    assert_eq!(rows(&mut kb, "reslot.kvSecond"), definite(&["[\"a\"]", "nil"]));
    let later = load_in_a_later_call(&mut kb, RESLOT_LATER, LoadOptions::default())
        .err()
        .map(crate::common::rendered_load_errors)
        .unwrap_or_default();
    let one = load_errors_of(&reslot_first(&format!("{second}  fact kv([], [\"b\"])\n")));
    assert_eq!(one.len(), 1, "one load of both refuses the goal: {one:?}");
    assert!(
        one[0].contains("this goal over `kv`'s facts leaves the type of its column `_1` open"),
        "{one:?}"
    );
    assert_eq!(later, one, "the later load is refused as one load of both is");
}

/// The first load of the woven rows: `kwAt`'s requirement is woven into its body, and `kwString`
/// selects `kw`'s facts at `String` through it. As in [`reslot_first`], `kw`'s one open slot is
/// its second column's `T`. `extra` is written at its end.
fn woven_first(extra: &str) -> String {
    format!(
        "\nnamespace s34.woven\n  import anthill.prelude.{{Int64, String, List}}\n  \
         import anthill.reflect.SortDomain\n\n  \
         fact kw([1], [])\n  fact kw([1], [\"a\"])\n  \
         rule kwAt[E](?b: List[T = E]) :- SortDomain[T = E], kw([1], ?b)\n  \
         rule kwString(?b) :- kwAt[E = String](?b)\n{extra}end\n"
    )
}

/// `fact kw([], ["b"])`, the later load of the woven rows: `[]` in `kw`'s first column opens that
/// column's `T`, a second slot.
const WOVEN_OPENS: &str = "namespace s34.woven\n  fact kw([], [\"b\"])\nend\n";

/// A LATER LOAD THAT FILES AGAIN THE FACTS A WOVEN CLAUSE SELECTS IS REFUSED (Q2 of the S3.4
/// review; the user, 2026-12-05). `kwAt`'s body was woven by the first load and is not typed
/// again, so its goal keeps the key it was typed at: one slot. Once the later load files `kw`'s
/// facts under two, that key matches no fact, and `kwString` would answer nothing. One load of all
/// three answers `nil` and `["a"]`, the answers before the later load.
///
/// A later load that keeps `kw`'s slots files no earlier fact again, and loads: `kwString` answers
/// its fact too.
///
/// The refused load does not unwind: its fact stays filed, and `kwString` still selects by the old
/// key. So a load after it is refused again, as one after a refused equality is.
///
/// FAILS with the refusal backed out (`refuse_elaborated_reader`): the later load is accepted, and
/// `kwString` answers nothing. FAILS with the refusal raised by the refused load alone, not
/// recorded (`report_stale_fact_selections`): the load after it is accepted. The answers before it,
/// the one load's and the load that keeps the slots pass either way, by design: they are the
/// controls.
#[test]
fn a_later_load_that_files_again_the_facts_a_woven_clause_selects_is_refused() {
    let mut kb = load_kb_with(&woven_first(""));
    assert_eq!(rows(&mut kb, "woven.kwString"), definite(&["[\"a\"]", "nil"]));
    let keeps = "namespace s34.woven\n  fact kw([1], [\"c\"])\nend\n";
    expect_loaded(load_in_a_later_call(&mut kb, keeps, LoadOptions::default()));
    assert_eq!(rows(&mut kb, "woven.kwString"), definite(&["[\"a\"]", "[\"c\"]", "nil"]));

    let mut kb = load_kb_with(&woven_first(""));
    let later = load_in_a_later_call(&mut kb, WOVEN_OPENS, LoadOptions::default())
        .err()
        .map(crate::common::rendered_load_errors)
        .unwrap_or_default();
    // At the later load's fact, line 2, column 8.
    assert_eq!(later.len(), 1, "{later:?}");
    // The refused load does not unwind, and `kwString` still selects by the old key: every load
    // after it is refused again, with the same error.
    let after = load_in_a_later_call(&mut kb, "namespace s34.woven\n  fact other(1)\nend\n", LoadOptions::default())
        .err()
        .map(crate::common::rendered_load_errors)
        .unwrap_or_default();
    assert_eq!(after, later, "a load after the refused one is refused again");
    assert_eq!(
        later,
        vec!["2:8: A fact for 's34.woven.kw' changes the types its facts are looked up by. \
              's34.woven.kwAt' was loaded earlier and looks them up by the old types. Its body was \
              built with its providers at that load, and is not checked again. Load them in one \
              call"
            .to_string()],
    );

    let mut one = load_kb_with(&woven_first("  fact kw([], [\"b\"])\n"));
    assert_eq!(rows(&mut one, "woven.kwString"), definite(&["[\"a\"]", "nil"]));
}

/// A LATER LOAD THAT MAKES A RELATION ONE OF NO TYPE LOADS OVER A WOVEN CLAUSE. A rule among
/// `kw`'s clauses makes it no relation of facts: each clause is filed with no key, and a goal on it
/// is matched against every head, whatever key it holds. So `kwAt`'s woven goal selects what one
/// load of both selects.
///
/// FAILS with the refusal made where the relation is filed with no key too
/// (`Refiled::by_type`): the later load is refused. Since 077 S3b step 5 the later clause reads a
/// dictionary, its column a check-only one at `List[T = String]`, so it FAILS under that step's [L]
/// too (the row below). The one load's answers pass either way: they are the control.
#[test]
fn a_later_load_that_makes_a_relation_one_of_no_type_loads_over_a_woven_clause() {
    let rule = "  rule kw([1], ?b) :- ?b <=> [\"r\"]\n";
    let mut kb = load_kb_with(&woven_first(""));
    expect_loaded(load_in_a_later_call(
        &mut kb,
        &format!("namespace s34.woven\n  import anthill.prelude.{{String, List}}\n{rule}end\n"),
        LoadOptions::default(),
    ));
    let mut one = load_kb_with(&woven_first(rule));
    let answers = rows(&mut one, "woven.kwString");
    assert_eq!(answers, definite(&["[\"a\"]", "[\"r\"]", "nil"]));
    assert_eq!(rows(&mut kb, "woven.kwString"), answers);
}

/// A LATER LOAD'S CLAUSE THAT READS A DICTIONARY LOADS OVER A WOVEN CLAUSE, AND ANSWERS AS ONE LOAD
/// (077 S3b step 5). `rule kw([1], ?b: List[T = String]) :- ?b <=> ["r"]` reads its column's
/// dictionary, and `kwAt`'s goal was woven by the first load with no slot for it. The layout the
/// slots follow is `kw`'s clauses in load order, so the later clause comes after every clause the
/// goal was woven for, and its read finds its own dictionary, as a read nothing was routed to
/// does. Before step 5 the open looked the slot up and panicked: "a citation marker carries one
/// slot per position of its relation's layout".
///
/// FAILS under step 5's [L] (the slot is looked up, and the open panics). The one load's answers
/// pass either way: they are the control.
#[test]
fn a_later_load_whose_clause_reads_a_dictionary_loads_over_a_woven_clause() {
    let rule = "  rule kw([1], ?b: List[T = String]) :- ?b <=> [\"r\"]\n";
    let mut kb = load_kb_with(&woven_first(""));
    expect_loaded(load_in_a_later_call(
        &mut kb,
        &format!("namespace s34.woven\n  import anthill.prelude.{{String, List}}\n{rule}end\n"),
        LoadOptions::default(),
    ));
    let mut one = load_kb_with(&woven_first(rule));
    let answers = rows(&mut one, "woven.kwString");
    assert_eq!(answers, definite(&["[\"a\"]", "[\"r\"]", "nil"]));
    assert_eq!(rows(&mut kb, "woven.kwString"), answers);
}

/// The first load of the paired row: `kpBoth` passes `["z"]` to `firstOf`, whose parameter is of a
/// sort with abstract values, so its body holds the list paired with `List`'s dictionary (proposal
/// 073 §2). Its goal over `kp` is at `String`, its head's bound.
fn paired_first(extra: &str) -> String {
    format!(
        "\nnamespace s34.paired\n  import anthill.prelude.{{Int64, String, List, Option, Stream}}\n  \
         import anthill.prelude.Option.{{some}}\n\n  \
         operation firstOf(s: Stream[T = String, E = {{}}]) -> Option[T = String] = Stream.headOption(s)\n  \
         fact kp([1], [])\n  fact kp([1], [\"a\"])\n  \
         rule kpBoth(?b: List[T = String]) :- kp([1], ?b), firstOf([\"z\"]) <=> some(?)\n\
         {extra}end\n"
    )
}

/// A LATER LOAD THAT FILES AGAIN THE FACTS A CLAUSE WITH A PAIRED VALUE SELECTS IS REFUSED, as a
/// woven one is: such a body is not typed again either.
///
/// FAILS with the refusal backed out (`refuse_elaborated_reader`): the later load is accepted, and
/// `kpBoth` answers nothing. The answers before it and the one load's pass either way, by design.
#[test]
fn a_later_load_that_files_again_the_facts_a_paired_clause_selects_is_refused() {
    let mut kb = load_kb_with(&paired_first(""));
    assert_eq!(rows(&mut kb, "paired.kpBoth"), definite(&["[\"a\"]", "nil"]));
    let opens = "namespace s34.paired\n  fact kp([], [\"b\"])\nend\n";
    let later = load_in_a_later_call(&mut kb, opens, LoadOptions::default())
        .err()
        .map(crate::common::rendered_load_errors)
        .unwrap_or_default();
    assert_eq!(
        later,
        vec!["2:8: A fact for 's34.paired.kp' changes the types its facts are looked up by. \
              's34.paired.kpBoth' was loaded earlier and looks them up by the old types. Its body \
              was built with its providers at that load, and is not checked again. Load them in \
              one call"
            .to_string()],
    );
    let mut one = load_kb_with(&paired_first("  fact kp([], [\"b\"])\n"));
    assert_eq!(rows(&mut one, "paired.kpBoth"), definite(&["[\"a\"]", "nil"]));
}

/// A GOAL MEETS A FACT BY THE NAME OF EACH TYPE ARGUMENT, not by the symbol that labels it. A type
/// read off a written value labels its argument by the declared parameter, `Option.T`, and a type
/// a declaration writes by `T`: over `v: E`, the goal `c1(id: ?i, v: some("x"))` found nothing
/// beside the fact `c1(id: 1, v: some("x"))`, with no message, where `v: opt(1)` found it.
///
/// FAILS with the labels of a key left as they are (`key_type_at_depth`): each row but the last
/// two, which pass either way, by design.
#[test]
fn a_goal_writes_the_value_its_fact_holds() {
    let mut kb = load_kb_with(
        "namespace s34.labels\n  import anthill.prelude.{Int64, Option, String, List}\n  \
         import anthill.prelude.Option.{some}\n  \
         sort C[E]\n    entity c1(id: Int64, v: E)\n  end\n  import s34.labels.C.{c1}\n  \
         operation opt(n: Int64) -> Option[T = String] = some(\"x\")\n  \
         fact c1(id: 1, v: some(\"x\"))\n  fact c1(id: 2, v: [\"x\"])\n  \
         fact c1(id: 3, v: some([\"x\"]))\n  fact c1(id: 4, v: c1(id: 9, v: 3))\n  \
         fact c1(id: 5, v: some(1))\n  \
         rule option(?i) :- c1(id: ?i, v: some(\"x\"))\n  \
         rule named(?i) :- c1(id: ?i, v: ?v), ?v <=> some(\"x\")\n  \
         rule list(?i) :- c1(id: ?i, v: [\"x\"])\n  \
         rule nested(?i) :- c1(id: ?i, v: some([\"x\"]))\n  \
         rule own(?i) :- c1(id: ?i, v: c1(id: 9, v: 3))\n  \
         rule number(?i) :- c1(id: ?i, v: some(1))\n  \
         rule other(?i) :- c1(id: ?i, v: some(\"y\"))\n  \
         rule called(?i) :- c1(id: ?i, v: opt(1))\nend\n",
    );
    for (relation, found) in [
        ("option", "1"),
        ("named", "1"),
        ("list", "2"),
        ("nested", "3"),
        ("own", "4"),
        ("number", "5"),
        ("called", "1"),
    ] {
        assert_eq!(
            rows(&mut kb, &format!("labels.{relation}")),
            definite(&[found]),
            "{relation}"
        );
    }
    assert_eq!(rows(&mut kb, "labels.other"), definite(&[]));
}
