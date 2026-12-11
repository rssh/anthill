//! WI-20260911-5G28A — RULE HEAD TYPE VARIABLES: opened per CITATION at the typer, read
//! off the VALUE at the resolver, minted for UNWRITTEN parameters at the loader.
//!
//! FIVE AXES, FIVE BACK-OUTS. Each group names the edit that reddens it — one edit, except B,
//! whose three sites cover each other; a row that passes with its axis backed out is marked as
//! a control and says so.
//!
//!  A. `typing::relation_reference_type_applied`'s `type_mentions_flex_var` arm —
//!     make it fall through to `types_compatible`.
//!  B. The (in, out) READ of a value's type into a bound's variables — at THREE sites since
//!     WI-20260925-SHED7 and its review, each covering the others: `typing::pin_bound_from_value`
//!     (the typed head's guard in front of its body, `__domain_guard`, and a written `domain`),
//!     `typing::pin_bound_from_value_open` (the conform of the fill after it), and
//!     `lower_apply_domain`'s `NotYet(Some(_))` read (a condition's type, off a bound element). Back
//!     out ONE and every row here passes (the closed pin alone reddens only WT8WG's
//!     `a_written_bound_carrying_a_type_variable_is_read_off_the_value`, a written `domain`
//!     having no other reader — a row of 077 S3b step 2's refusal since, renamed
//!     `…_is_refused`); all THREE (both pins returning `NotApplicable`, the `NotYet(Some(_))`
//!     arm skipped) redden `a_tied_head_answers_definite_with_an_empty_residual`,
//!     `a_bound_body_decides_in_one_row`, `the_accepted_rigid_row_evaluates` and
//!     `the_bound_variable_is_opened_per_firing` — eleven rows over the domain suites,
//!     measured in SHED7's third review round.
//!  C. `KnowledgeBase::assert_rule_debruijn_with_bound_vars` — drop the `bound_vars` loop.
//!  D. `load::expand_unwritten_type_params_named`'s `Term::Ref` arm — return `t` unchanged.
//!  E. (RETIRED by WI-20260925-SHED7) `resolve::domain_member_goal_is_undetermined`. With
//!     the kernel `domain_member` retired no goal enumerates a free TYPE at all: a free
//!     element type is a condition of `List`'s `fill`, read only by its `cons` case and
//!     waiting there. `an_undetermined_element_type_delays_rather_than_enumerating` keeps
//!     the question, answered the new way — `[]` definite, then undecided skeletons.

use anthill_core::kb::term::Term;
use anthill_core::kb::term::TermId;
use anthill_core::kb::term_view::{TermView, ViewHead};
use anthill_core::kb::KnowledgeBase;
use anthill_core::persistence::print::TermPrinter;

// ── fixtures ───────────────────────────────────────────────────────────────────

/// The head that TIES two columns to one unwritten element type, plus an operation that
/// cites it with `params` and declares `ret`.
fn tied(params: &str, ret: &str) -> String {
    tied_requiring(params, ret, "")
}

/// [`tied`], the operation holding `requires` too. A citation at `x.T`, a projection of the
/// operation's own parameter, passes the `SortDomain` the operation holds there: holding none, it
/// is refused at load (077 S3.5d), as the rows at `x.T` would be.
fn tied_at_x(params: &str, ret: &str) -> String {
    tied_requiring(params, ret, " requires anthill.reflect.SortDomain[T = x.T]")
}

fn tied_requiring(params: &str, ret: &str, requires: &str) -> String {
    format!(
        "namespace zz5g28a\n\
         \x20 import anthill.prelude.{{List, Int64, String, EmptyStream}}\n\
         \n\
         \x20 rule my_rule(?x: List[T = ?t], ?res: List[T = ?t]) :- ?res <=> ?x\n\
         \n\
         \x20 operation o({params}) -> {ret}\n\
         \x20   effects {{Error, Error[EmptyStream]}}{requires}\n\
         \x20   = my_rule(x).head.res\n\
         end\n"
    )
}

/// The SAME program with the tie written out CONCRETELY — group A's control fixture. Its
/// columns mention no variable, so the new arm is never reached and all three rows read
/// the same with axis A backed out.
fn exact(params: &str, ret: &str) -> String {
    format!(
        "namespace zz5g28a\n\
         \x20 import anthill.prelude.{{List, Int64, String, EmptyStream}}\n\
         \n\
         \x20 rule my_rule(?x: List[T = Int64], ?res: List[T = Int64]) :- ?res <=> ?x\n\
         \n\
         \x20 operation o({params}) -> {ret}\n\
         \x20   effects {{Error, Error[EmptyStream]}}\n\
         \x20   = my_rule(x).head.res\n\
         end\n"
    )
}

// ── A. THE TYPER — a head's type variables open per CITATION ────────────────────

#[test]
fn a_concrete_argument_pins_the_tied_column() {
    crate::common::expect_loaded(crate::common::try_load_kb_with(&tied(
        "x: List[T = Int64]",
        "List[T = Int64]",
    )));
}

#[test]
fn a_mismatched_return_is_refused_through_the_pin() {
    // THE MESSAGE IS THE EVIDENCE, not merely the refusal. `?t := Int64` from the
    // argument, so the surviving `res` column walks out as `List[T = Int64]` and the
    // declared `List[T = String]` is what mismatches. Before this ticket the same program
    // was refused one step EARLIER — at the column bind, "argument binding column `x` has
    // an incompatible type" — which is also what the ACCEPTING row above said, so the two
    // were indistinguishable.
    crate::common::expect_load_errors(
        crate::common::try_load_kb_with(&tied("x: List[T = Int64]", "List[T = String]")),
        &["expected List[T = String], got List[T = Int64]"],
    );
}

#[test]
fn a_rigid_argument_pins_the_tie_to_its_own_projection() {
    crate::common::expect_loaded(crate::common::try_load_kb_with(&tied_at_x(
        "x: List, y: List",
        "List[T = x.T]",
    )));
}

#[test]
fn the_other_receivers_projection_is_refused() {
    // No receiver re-keying (path-dependent-types.md §4.1's deferred ζ step) is involved:
    // in a RULE the tie IS a variable, so `?t := o.x.T` and `y.T` is a different neutral —
    // refused by ordinary σ-equality of one projection.
    crate::common::expect_load_errors(
        crate::common::try_load_kb_with(&tied_at_x("x: List, y: List", "List[T = y.T]")),
        &["expected List[T = y.T], got List[T = x.T]"],
    );
}

#[test]
fn the_accepted_rigid_row_evaluates() {
    // IT LOADS IS NOT IT WORKS. The row above is a TYPING verdict; this drives the same
    // operation and asserts the VALUE, so a tie that typed clean and resolved to nothing
    // would be caught here. Driven through a nullary wrapper so the arguments are written
    // in anthill rather than assembled as host `Value`s.
    //
    // Since 077 S3.5b it guards `typing::passes_as_itself` too. `x.T` holds no variable, so
    // `instance_is_concrete` calls it concrete, and `op4`'s citation of `my_rule` passed it as
    // the type itself where it built no domain. The clause bound `?t` to it as written, and the
    // column refused `[a(), b()]`: MEASURED, `drive` raised. Fails with the projection test
    // taken out of `passes_as_itself`.
    let src = "namespace zz5g28ae\n\
               \x20 import anthill.prelude.{List, Int64, String, EmptyStream}\n\
               \n\
               \x20 sort Letter\n\
               \x20   entity a\n\
               \x20   entity b\n\
               \x20 end\n\
               \n\
               \x20 rule my_rule(?x: List[T = ?t], ?res: List[T = ?t]) :- ?res <=> ?x\n\
               \n\
               \x20 operation op4(x: List, y: List) -> List[T = x.T]\n\
               \x20   effects {Error, Error[EmptyStream]} requires anthill.reflect.SortDomain[T = x.T]\n\
               \x20   = my_rule(x).head.res\n\
               \n\
               \x20 operation drive() -> List[T = Letter]\n\
               \x20   effects {Error, Error[EmptyStream]}\n\
               \x20   = op4([a(), b()], [1])\n\
               end\n";
    let mut interp = crate::common::interp_for(src);
    let out = interp.call("zz5g28ae.drive", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("drive evaluates");
    // RENDERED, not `{:?}`-ed. The answer is a `Value::Node`, whose Debug is an occurrence
    // tree of `Symbol(1234)` handles — it contains no `a`, no `b` and no `1` as CONTENT, so
    // a `contains` over it measures the word "Span" and the digits of symbol ids. A first
    // cut asserted on that and passed vacuously.
    let rendered = match &out {
        anthill_core::eval::Value::Node(occ) => TermPrinter::new(interp.kb()).print_occurrence(occ),
        other => format!("{other:?}"),
    };
    // BOTH HALVES: that it IS `x`'s list, and that it is NOT `y`'s — the second is the
    // whole claim the rigid tie makes, and without it the row would pass on an operation
    // that returned either argument.
    assert!(
        rendered.contains('a') && rendered.contains('b'),
        "op4([a(), b()], [1]) must answer the FIRST list by value, got `{rendered}`",
    );
    assert!(
        !rendered.contains('1'),
        "it must be `x`'s list and not `y`'s — a `1` means the tie resolved to the wrong \
         argument, got `{rendered}`",
    );
}

// ── A-control: the exactly-typed head reads the same either way ─────────────────

#[test]
fn control_an_exact_column_accepts_its_own_type() {
    crate::common::expect_loaded(crate::common::try_load_kb_with(&exact(
        "x: List[T = Int64]",
        "List[T = Int64]",
    )));
}

#[test]
fn control_an_exact_column_refuses_a_wrong_return() {
    crate::common::expect_load_errors(
        crate::common::try_load_kb_with(&exact("x: List[T = Int64]", "List[T = String]")),
        &["expected List[T = String], got List[T = Int64]"],
    );
}

#[test]
fn control_an_exact_column_refuses_a_rigid_argument() {
    // A rigid is not `Int64`, and this stays a COLUMN-BIND refusal: the column type
    // mentions no variable, so the new arm is not reached. PASSES EITHER WAY BY DESIGN.
    crate::common::expect_load_errors(
        crate::common::try_load_kb_with(&exact("x: List, y: List", "List[T = x.T]")),
        &["argument binding column `x` has an incompatible type"],
    );
}

// ── B/C. THE RESOLVER — the type read off the value, and opened per firing ──────

const RES: &str = "namespace zz5g28ar\n\
                   \x20 import anthill.prelude.{List, Int64, String}\n\
                   \x20 rule my_rule(?x: List[T = ?t], ?res: List[T = ?t]) :- ?res <=> ?x\n\
                   \x20 rule answers([1, 2]) :- my_rule([1, 2], ?r), ?r <=> [1, 2]\n\
                   \x20 rule two_calls(1) :- my_rule([1, 2], ?a), my_rule([\"s\"], ?b)\n\
                   end\n";

#[test]
fn a_tied_head_answers_definite_with_an_empty_residual() {
    // AXIS B. Before this ticket the same goal answered `?r = [1, 2]` as a CONDITIONAL,
    // carrying `domain([1, 2], List(T: ?t))` twice undischarged — the value was ground,
    // its type was known, and the bound PARKED. `definite_unary` is what makes the
    // difference assertable: `query_unary(..).len()` counts a floundered answer too.
    let mut kb = crate::common::load_kb_with(RES);
    assert_eq!(
        crate::common::definite_unary(&mut kb, "zz5g28ar.answers").len(),
        1,
        "the tie must DECIDE, not residualize",
    );
}

#[test]
fn the_tie_refuses_a_mismatched_second_column_where_read() {
    // The refusing direction of a tie: the second argument against the column the first one
    // fixes (068-implementation §6.2, decision 3), in one sentence at a query and in a clause.
    // A query is typed as a rule body is (077 S3.5c item 6, decided with the user 2026-12-07).
    // Before, the query reached the resolver, where the body `?res <=> ?x` refuted `["a"]`
    // against `[1, 2]` before any type test decided it; that refutation stays, as the guard, and
    // no written goal reaches it now. PASSES UNDER AXIS B BY DESIGN: the typing refuses both
    // before the resolver runs. The pin's own refuting direction is `wi_shed7_fillable_test`'s
    // `tieBad`, which axis B reddens.
    let words = "type mismatch in cons.head (entity-field): expected Int64, got String";
    let mut kb = crate::common::load_kb_with(RES);
    crate::common::assert_refused_naming(
        &crate::common::query_pattern_refusals(&mut kb, "zz5g28ar.my_rule([1, 2], [\"a\"])"),
        &[words],
        "the query",
    );
    let errs = crate::common::load_errors_of(&RES.replace(
        "end\n",
        "  rule mismatched([1, 2]) :- my_rule([1, 2], [\"a\"])\nend\n",
    ));
    assert!(errs.len() == 1 && errs[0].contains(words), "{errs:#?}");
}

#[test]
fn the_bound_variable_is_opened_per_firing() {
    // AXIS C, and it is the row the ticket's own text got wrong: 5G28A states "the
    // variable is opened per resolution", and on the delivered tree it was NOT — a bound's
    // `?t` was a `Var::Global` in no frame (`globals` was `[x, res]`, while the twin rule
    // `p(?x) :- q(?x, ?y)` had its BODY-ONLY `?y` in the frame). Nothing had ever bound one,
    // so the sharing was invisible; the (in, out) read of axis B is what makes it a leak.
    // MEASURED with the frame admission backed out: this answers NO SOLUTIONS, because the
    // first call's `?t := Int64` refutes the second call's `List[T = String]`.
    let mut kb = crate::common::load_kb_with(RES);
    assert_eq!(
        crate::common::definite_unary(&mut kb, "zz5g28ar.two_calls").len(),
        1,
        "two citations of one rule are two instantiations of its bound's variable",
    );
}

// ── D. THE LOADER — an unwritten parameter becomes a rule-scoped variable ───────

const NEST: &str = "namespace zz5g28an\n\
                    \x20 import anthill.prelude.{List}\n\
                    \x20 sort Letter\n\
                    \x20   entity a\n\
                    \x20   entity b\n\
                    \x20   entity c\n\
                    \x20 end\n\
                    \x20 rule nest(?w: List[T = List]) :- true\n\
                    \x20 rule anylist(?w: List) :- true\n\
                    \x20 rule nested_row(?r) :- ?r <=> [[a()]], nest(?r)\n\
                    end\n";

/// The stored bound of `qn`'s single clause, rendered.
fn bound_of(kb: &KnowledgeBase, qn: &str) -> String {
    let rid = kb
        .rule_id_by_qn(qn)
        .unwrap_or_else(|| panic!("no rule {qn}"));
    let bounds = kb.rule_type_bounds(rid);
    assert_eq!(bounds.len(), 1, "{qn} has exactly one bound");
    crate::common::print_type(kb, &bounds[0].1)
}

#[test]
fn an_unwritten_parameter_becomes_a_rule_scoped_variable() {
    // AXIS D. `Ref(List)` and the nullary `Fn{List}` are ONE spelling (WI-20260902-CZJ2N)
    // and neither names an element type; before this ticket `?w: List` stayed `Ref(List)`
    // and WI-743's determinacy gate SKIPPED its member goal, silently.
    let kb = crate::common::load_kb_with(NEST);
    let b = bound_of(&kb, "zz5g28an.anylist");
    assert!(
        b.contains("List") && b.contains('?'),
        "an unwritten parameter must be written as a variable, got `{b}`",
    );
}

#[test]
fn the_expansion_is_recursive_at_every_depth() {
    // AXIS D, the nested row: `List[T = List]` writes the INNER sort's parameter too.
    let kb = crate::common::load_kb_with(NEST);
    let b = bound_of(&kb, "zz5g28an.nest");
    let depth = b.matches("List").count();
    assert!(depth >= 2, "both `List`s must survive, got `{b}`");
    assert!(
        b.contains('?'),
        "the inner `List`'s unwritten parameter must be a variable, got `{b}`",
    );
}

#[test]
fn a_bound_body_decides_in_one_row() {
    // AXES B+D together: `nested_row` binds `?r` outright and cites `nest` at it, so it has at
    // most ONE answer. Axis B's three sites backed out redden it (measured); WI-743 recorded 20
    // rows for it with the determinacy gate lifted as well. `nest`'s own body bound the value
    // until 060.1 §9 item 3 quantified the slot its bound leaves open, which a body may not fix
    // (`w.T.T`, made `Letter`); the value reaches the bound through the citation now, and
    // axis B reddens this shape too (re-measured 2026-12-03).
    let mut kb = crate::common::load_kb_with(NEST);
    assert_eq!(
        crate::common::definite_unary(&mut kb, "zz5g28an.nested_row").len(),
        1
    );
}

// ── the generated member goal is PRESENT ───────────────────────────────────────

/// Does `qn`'s clause carry a body goal on `functor_qn`?
fn body_mentions(kb: &KnowledgeBase, qn: &str, functor_qn: &str) -> bool {
    let Some(target) = kb.try_resolve_symbol(functor_qn) else {
        return false;
    };
    let rid = kb
        .rule_id_by_qn(qn)
        .unwrap_or_else(|| panic!("no rule {qn}"));
    kb.rule_body_nodes(rid).iter().any(|n| {
        matches!(
            TermView::head(&anthill_core::eval::Value::Node(n.clone()), kb),
            ViewHead::Functor { functor: f, .. } if f == target
        )
    })
}

#[test]
fn a_variable_bearing_bound_still_gets_its_member_goal() {
    // AXES B+D's enablement: WI-743 gated the member goal at LOAD on the bound naming a
    // determinate type, which a `?t` bound never does. Lifting that gate is what lets a
    // typed head with an unwritten or tied parameter GENERATE at all — and it is safe only
    // because the value now pins the type (axis B) and mode (out) delays (axis E).
    //
    // WI-20260925-SHED7: the goal is `apply_domain(?d, ?x, B)` — conform, then fill through
    // the clause's `SortDomain` dictionary or, with no caller, through `B` itself.
    let kb = crate::common::load_kb_with(NEST);
    assert!(
        body_mentions(&kb, "zz5g28an.anylist", "anthill.kernel.apply_domain"),
        "the fill goal must be generated for a `?t`-bearing bound",
    );
    assert!(body_mentions(&kb, "zz5g28an.nest", "anthill.kernel.apply_domain"));
}

// ── E. MODE (out) OVER AN UNDETERMINED TYPE DELAYS ─────────────────────────────

#[test]
fn an_undetermined_element_type_delays_rather_than_enumerating() {
    // AXIS E's question, answered by WI-20260925-SHED7 without enumerating TYPES: with
    // `?t` free, `anylist`'s element domain is never guessed. `List`'s `fill` reads its
    // element's dictionary only in the `cons` case — `[]` needs none, a DEFINITE row
    // (060 §2.3: a condition is resolved when `fill` reads it) — and every longer list's
    // element fill WAITS on `?t`, which nothing pins, so each is undecided, loud at the
    // drain on WI-737's route. Before SHED7 the goal delayed whole and the relation had
    // no definite row; enumerating types instead was a product of two infinite streams
    // that never came back.
    //
    // READ LAZILY: the generator is infinite, and an eager drain would stop only at the
    // resolver's depth cap — a truncation, not an answer.
    //
    // 060.1 §9 and 077 S3.5c answered it again: `?t` is `anylist`'s own type parameter, fixed at
    // each citation. A query that fixes none is refused where it is asked, as a file refuses it,
    // so no element domain is guessed, enumerated or read off a value. A query at a type fills
    // that type's lists, each definite.
    let mut kb = crate::common::load_kb_with(NEST);
    let refused = crate::common::try_query_unary(&mut kb, "zz5g28an.anylist")
        .expect_err("a bare `anylist(?r)` fixes no element type");
    assert!(refused.to_string().contains("nothing fixes its `T`"), "{refused}");
    let first = crate::common::first_pattern_unary(
        &mut kb,
        "zz5g28an.anylist(?r: anthill.prelude.List[T = zz5g28an.Letter])",
        3,
    );
    let shown: Vec<(String, bool)> = first.iter().map(|(v, d)| (crate::common::show_value(&kb, v), *d)).collect();
    assert_eq!(
        shown,
        [("nil".to_string(), true), ("[a]".to_string(), true), ("[b]".to_string(), true)],
        "`[]`, then the `Letter` lists",
    );
}

// ── DECISION A, REVERSED BY 060.1 §9 item 1: the `[T]` introducer is the rule's type parameter ──

#[test]
fn an_unbounded_introducer_is_the_rules_type_parameter() {
    // THE DECISION THIS TICKET SETTLED, AND §9 REVERSED (WI-20261127-DAPCN S2). This ticket kept
    // WI-582's refusal of an introducer no guard bounds, naming the TIE spelling `?A` as the
    // repair: the guarded `[T]` records the SPEC (a nominal bound, proposal 060 §3's anchor),
    // `?t` a tie with nothing required, and one spelling must not mean both. 060.1 §9 item 1
    // decided it the other way: an introducer declares the rule's TYPE PARAMETER and nothing
    // else, a guard being written only for a requirement; rigid in the body and fixed at each
    // citation (item 2). So `rule g[A](?a: A, ?b) :- one(?a, ?b)` over `one(1, 2)` is refused —
    // its body fixes `A` at `Int64` — and the tie spelling, which fixes nothing, loads.
    //
    // FAILS with the introducer refused as before (WI-582's message), and with the parameter
    // read as a variable of the clause's own (the body's `Int64` then binds it).
    crate::common::expect_load_errors(
        crate::common::try_load_kb_with(
            "namespace zz5g28ai\n\
             \x20 import anthill.prelude.{Int64}\n\
             \x20 rule g[A](?a: A, ?b) :- one(?a, ?b)\n\
             \x20 rule one(1, 2) :- true\n\
             end\n",
        ),
        &["type mismatch in g.A (rule-type-parameter): expected A, got Int64"],
    );
    // The tie spelling, `?A`, is no introducer: S2 left it alone, read off the value, and it
    // passed either way BY DESIGN — a control that S2 touched nothing but the introducer. §9's
    // S3 quantifies it too (item 3): its body may fix it no more than the introducer's.
    crate::common::expect_load_errors(
        crate::common::try_load_kb_with(
            "namespace zz5g28aj\n\
             \x20 import anthill.prelude.{Int64, List}\n\
             \x20 rule g(?a: List[T = ?A], ?b) :- one(?a, ?b)\n\
             \x20 rule one([1], 2) :- true\n\
             end\n",
        ),
        &["type mismatch in g.?A (rule-type-parameter): expected ?A, got Int64"],
    );
}

// ── F. THE CORPUS CENSUS, asserted rather than grepped ─────────────────────────

#[test]
fn the_shipped_corpus_has_no_unwritten_parameter_in_a_rule_head_bound() {
    // THE POPULATION, NOT A FIXTURE. The acceptance asks how many corpus typed heads change
    // their answer count under the loader's expansion and the gate lift. This asks the KB:
    // every bound the stdlib installs must already name its parameters in full, so the
    // expansion is a no-op for all of them and NO corpus answer count moves.
    //
    // It is also the tripwire for the other direction: a future stdlib rule written
    // `?x: List` starts generating a member goal, and this row is where that is noticed.
    let mut kb = crate::common::load_kb_with(
        "namespace zz5g28acensus\n  import anthill.prelude.{List}\nend\n",
    );
    let bounds: Vec<anthill_core::eval::Value> = kb
        .live_rule_ids()
        .into_iter()
        .flat_map(|rid| kb.rule_type_bounds(rid).iter().map(|(_, b)| b.clone()).collect::<Vec<_>>())
        .collect();
    let mut unwritten: Vec<String> = Vec::new();
    for bound in bounds {
        let bound = crate::common::type_as_term(&mut kb, &bound);
        if term_mentions_bare_parameterised_sort(&kb, bound) {
            unwritten.push(TermPrinter::new(&kb).print_term(bound));
        }
    }
    assert!(
        unwritten.is_empty(),
        "corpus bounds naming a parameterised sort bare: {unwritten:?}",
    );
}

/// A `Term::Ref` / nullary `Term::Fn` on a sort that DECLARES type parameters — the shape
/// `load::expand_unwritten_type_params` rewrites. Reads the stored (De Bruijn-closed) term,
/// which is what the sweep left behind.
fn term_mentions_bare_parameterised_sort(kb: &KnowledgeBase, t: TermId) -> bool {
    match kb.get_term(t) {
        Term::Ref(s) => !kb.type_params_of_sort(*s).is_empty(),
        Term::Fn {
            functor,
            pos_args,
            named_args,
        } => {
            if pos_args.is_empty() && named_args.is_empty() {
                return !kb.type_params_of_sort(*functor).is_empty();
            }
            let children: Vec<_> = pos_args
                .iter()
                .copied()
                .chain(named_args.iter().map(|&(_, c)| c))
                .collect();
            children
                .into_iter()
                .any(|c| term_mentions_bare_parameterised_sort(kb, c))
        }
        _ => false,
    }
}
