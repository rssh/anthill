//! WI-20261128-XFD17 — a head is data, and a field declared `Term` reads as any other.
//!
//! Proposal 068 §1.3, as decided with the user on 2026-11-29 (the analysis and the measurements
//! are `docs/design/term-positions-and-quotes.md` and `docs/measurements/068-1.3-term-positions/`).
//! A head is stored and matched as written: nothing in it is computed, and nothing is wrapped.
//! A call of an operation written there is a law about the operation, which a goal computing the
//! call does not meet. Code held as data is written `quoted(term: …)`, the one quote context,
//! on both sides, and a quote of a NAME is the name itself (decided with the user, option A), so
//! `quoted(term: Tagged.tagged)` meets the bare name a reflection fact stores. That strips one
//! level, the name's own: `quoted(term: quoted(term: K))` is `quoted(term: K)`. A field declared
//! `anthill.reflect.Term` is no quote context of its own: a const in it is its value, a bare
//! entity name its construction, a name that resolves to nothing is judged, and a query reads it
//! as a rule body does.
//!
//! ## MEASURED before the change (the CLI on 62973762d, record `u` / `l` / `t`)
//!
//! | written | before | after |
//! |---|---|---|
//! | `fact held(w: Witness(goal: not(true)))` + the same goal in a body | no solutions: the fact stored `quoted(term: not(true))` | 1 |
//! | the same as a query | no solutions | 1 |
//! | `held(w: ?w)` over `fact held(w: Witness(goal: id(true)))` | `Witness(goal: quoted(term: id(true)))` | `Witness(goal: id(true))` |
//! | `fact tw(TermWrapper(x: K))`, `const K: Int64 = 5` | `TermWrapper(x: K)` | `TermWrapper(x: 5)` |
//! | `?r <=> Witness(goal: not(true))` | `Witness(goal: not(true))` | `Witness(goal: false)` |
//! | `fact h(Holder(t: nosuch(1)))` | loads: a `Term` field's names were not judged | refused, "names nothing" |
//! | `fact tw(TermWrapper(x: quoted(term: K)))` | `TermWrapper(x: quoted(term: K))` | `TermWrapper(x: K)`, the name |
//! | `Subject(name: quoted(term: Tagged.tagged))` joined with `DeclarationMeta(name: ?s …)` | no row | the block's row |
//! | `fact Tag(n: 3, code: quoted(term: quoted(term: Int64.add(1, 2))))` (record `e`) | three levels: the field's wrap over the two written | the two written |
//!
//! NOT MOVED, by the rule's own terms: a goal written `held(w: Witness(goal: id(true)))` meets no
//! `fact held(w: Witness(goal: id(true)))` before or after. Before, the fact held the wrapper;
//! now it holds the law `id(true)`, and the goal computes `id(true)` to `true` (068 §1). The code
//! held as data is written quoted on both sides, and that pair matched before as it does now.
//!
//! ## What fails when the change is backed out — MEASURED
//!
//! Backed out = `Loader::convert_arg_value` quoting every field declared `Term` again and
//! storing a head's call in a `Term` field as `quoted(term: …)`, with `entity_field_is_quoted`
//! answering for every such field. FAIL: `a_not_true_fact_meets_its_goal_and_its_query`,
//! `a_head_stores_what_is_written`, `a_term_field_reads_as_any_other` and
//! `a_connective_in_a_computed_slot_is_the_bool_op` (measured on the first nine rows, before
//! `a_quote_of_a_quote_keeps_one_level` was added). Backed out = the quote-of-a-name rule at
//! all its sites, each answering `None`: `quoted_bare_name`, `Loader::quoted_dotted_name` (the
//! term and occurrence walks), the query walk's dotted name, and the term view's
//! `quoted_name_inner`: FAIL `a_quote_of_a_name_is_the_name`,
//! `a_quoted_name_meets_what_reflection_stores` and `a_quote_of_a_quote_keeps_one_level`.
//! Backed out = `Loader::quote_written_inside` answering `false`, so the rule is asked of the
//! converted content, which is already the name: FAIL `a_quote_of_a_quote_keeps_one_level`
//! alone, the two levels stored as `Witness(goal: K)`. Backed out = the rule stripping a quote
//! in an equation's sides too (its `ConstFold::Off` condition): FAIL
//! `an_equation_keeps_a_quoted_name_quoted` alone.
//! PASS EITHER WAY BY DESIGN — the controls: `a_call_in_a_head_is_a_law_no_goal_meets`,
//! `code_held_as_data_is_quoted_on_both_sides` and
//! `a_predicate_and_a_literal_in_a_term_field_match`.

use crate::common::{load_errors_of, load_kb_with, pattern_answer_counts, shown_rows};
use anthill_core::kb::KnowledgeBase;

const SRC: &str = r#"
namespace xfd17
  import anthill.prelude.{Int64, String}
  import anthill.reflect.{Term, quoted}
  entity Witness(goal: Term)
  entity TermWrapper(x: Term)
  entity Holder(t: Term)
  entity WorkItem(id: String, title: String)
  operation id(b: Bool) -> Bool = b
  const K: Int64 = 5
  fact held(w: Witness(goal: not(true)))
  fact held(w: Witness(goal: id(true)))
  fact held(w: Witness(goal: quoted(term: id(true))))
  fact tw(TermWrapper(x: K))
  fact tw(TermWrapper(x: quoted(term: K)))
  fact tw(TermWrapper(x: quoted(term: WorkItem)))
  fact entity_name(Holder(t: WorkItem))
  rule stored(?w) :- held(w: ?w)
  rule e_not(1) :- held(w: Witness(goal: not(true)))
  rule e_id(1) :- held(w: Witness(goal: id(true)))
  rule e_quoted(1) :- held(w: Witness(goal: quoted(term: id(true))))
  rule tws(?w) :- tw(?w)
  rule tw_value(1) :- tw(TermWrapper(x: 5))
  rule tw_qname(1) :- tw(TermWrapper(x: quoted(term: K)))
  rule tw_qentity(1) :- tw(TermWrapper(x: quoted(term: WorkItem)))
  rule en(?h) :- entity_name(?h)
  rule computed(?r) :- ?r <=> Witness(goal: not(true))
end
"#;

/// The controls of the ticket: a predicate and a literal in the same field. Their own fixture,
/// since a fact holding the literal `true` would meet the goal `held(w: Witness(goal: id(true)))`
/// once that goal computes `id(true)`, and [`a_call_in_a_head_is_a_law_no_goal_meets`] would
/// measure nothing.
const CONTROL_SRC: &str = r#"
namespace xfd17.control
  import anthill.reflect.{Term}
  entity Witness(goal: Term)
  fact r
  fact held(w: Witness(goal: r))
  fact held(w: Witness(goal: true))
  rule c_pred(1) :- held(w: Witness(goal: r))
  rule c_lit(1) :- held(w: Witness(goal: true))
end
"#;

/// A quote of a quote, and one quote taken apart by a pattern. Rule (A) strips ONE level, the
/// name's own, and is asked of what is WRITTEN inside the quote (decided with the user
/// 2026-11-29: "it should match quoted(quoted(term: K))").
const TWO_LEVELS_SRC: &str = r#"
namespace xfd17.two
  import anthill.prelude.{Int64}
  import anthill.reflect.{Term, quoted}
  entity Witness(goal: Term)
  const K: Int64 = 5
  fact held(w: Witness(goal: quoted(term: quoted(term: K))))
  fact held1(w: Witness(goal: quoted(term: K)))
  fact held2(w: Witness(goal: anthill.reflect.quoted(term: anthill.reflect.quoted(term: K))))
  rule stored(?w) :- held(w: ?w)
  rule stored2(?w) :- held2(w: ?w)
  rule part(?c) :- held(w: Witness(goal: quoted(term: ?c)))
  rule goal_two(1) :- held(w: Witness(goal: quoted(term: quoted(term: K))))
  rule part1(?c) :- held1(w: Witness(goal: quoted(term: ?c)))
  rule bare1(?g) :- held1(w: Witness(goal: ?g))
end
"#;

/// A quoted name in a `@[simp]` replacement. An equation's sides keep a const as its name for
/// the body they are spliced into, so there the quote is what marks the name as data.
const SIMP_SRC: &str = r#"
namespace xfd17.simp
  import anthill.prelude.{Int64}
  import anthill.reflect.{Term, quoted}
  import xfd17.simp.K.{seven}
  sort K
    const seven: Int64 = 7
  end
  entity Q(pattern: Term)
  operation f2(a: Int64) -> Q
  rule r2: f2(?a) <=> Q(pattern: quoted(term: seven)) @[simp]
  operation h2(a: Int64) -> Q = f2(a)
  fact held2(q: Q(pattern: quoted(term: seven)))
  rule hit2(1) :- ?q <=> f2(1), held2(q: ?q)
  rule viaop2(?q) :- ?q <=> h2(1)
end
"#;

fn kb() -> KnowledgeBase {
    load_kb_with(SRC)
}

/// Every answer of `<ns>.<rule>`, rendered, each asserted DEFINITE.
fn definite(kb: &mut KnowledgeBase, qn: &str) -> Vec<String> {
    let rows = shown_rows(kb, qn);
    for (row, is_definite) in &rows {
        assert!(*is_definite, "`{qn}` answered `{row}` CONDITIONALLY: {rows:?}");
    }
    let mut rows: Vec<String> = rows.into_iter().map(|(row, _)| row).collect();
    rows.sort();
    rows
}

/// The ticket's rows 1 and 2: the fact and the goal, and the query, build one term.
#[test]
fn a_not_true_fact_meets_its_goal_and_its_query() {
    let mut kb = kb();
    assert_eq!(definite(&mut kb, "xfd17.e_not"), ["1"], "the goal finds the fact written as it is");
    assert_eq!(
        pattern_answer_counts(&mut kb, "xfd17.held(w: xfd17.Witness(goal: not(true)))"),
        (1, 1),
        "the query finds it too"
    );
}

/// The ticket's row 4: a head stores what is written, with no wrapper.
#[test]
fn a_head_stores_what_is_written() {
    let mut kb = kb();
    assert_eq!(
        definite(&mut kb, "xfd17.stored"),
        [
            "Witness(goal: id(true))",
            "Witness(goal: not(true))",
            "Witness(goal: quoted(term: id(true)))",
        ],
    );
}

/// CONTROL, passes either way: a call in a head is a law about the operation, and a goal, which
/// computes the call, does not meet it, as a query does not.
#[test]
fn a_call_in_a_head_is_a_law_no_goal_meets() {
    let mut kb = kb();
    assert!(definite(&mut kb, "xfd17.e_id").is_empty(), "the goal computes `id(true)` to `true`");
    assert_eq!(
        pattern_answer_counts(&mut kb, "xfd17.held(w: xfd17.Witness(goal: xfd17.id(true)))"),
        (0, 0),
        "a query reads the field as a rule body does"
    );
}

/// CONTROL, passes either way: code held as data is written quoted on both sides, and meets.
#[test]
fn code_held_as_data_is_quoted_on_both_sides() {
    let mut kb = kb();
    assert_eq!(definite(&mut kb, "xfd17.e_quoted"), ["1"]);
    assert_eq!(
        pattern_answer_counts(
            &mut kb,
            "xfd17.held(w: xfd17.Witness(goal: anthill.reflect.quoted(term: xfd17.id(true))))"
        ),
        (1, 1),
    );
}

/// A field declared `Term` reads as any other: a const in it is its value, a bare entity name
/// its construction, and a name that resolves to nothing is judged.
#[test]
fn a_term_field_reads_as_any_other() {
    let mut kb = kb();
    assert_eq!(definite(&mut kb, "xfd17.tw_value"), ["1"], "`TermWrapper(x: K)` holds `5`");
    assert!(
        definite(&mut kb, "xfd17.tws").contains(&"TermWrapper(x: 5)".to_string()),
        "the const is its value: {:?}",
        definite(&mut kb, "xfd17.tws")
    );
    assert_eq!(
        definite(&mut kb, "xfd17.en"),
        ["Holder(t: WorkItem(id: ?id, title: ?title))"],
        "a bare entity name is its construction, each field fresh"
    );
    let errors = load_errors_of(
        r#"
namespace xfd17.undeclared
  import anthill.reflect.{Term}
  entity Holder(t: Term)
  fact h(Holder(t: nosuch(1)))
end
"#,
    );
    assert!(
        errors.iter().any(|e| e.contains("`nosuch` names nothing")),
        "a name in a `Term` field is judged as anywhere else: {errors:?}"
    );
}

/// A quote of a NAME is the name: `quoted(term: K)` is the name `K`, not its value, and
/// `quoted(term: WorkItem)` the name `WorkItem`, not an instance. A goal written the same way
/// meets it, and so does a query, with the name written qualified.
#[test]
fn a_quote_of_a_name_is_the_name() {
    let mut kb = kb();
    let rows = definite(&mut kb, "xfd17.tws");
    for want in ["TermWrapper(x: K)", "TermWrapper(x: WorkItem)"] {
        assert!(rows.contains(&want.to_string()), "{want} in {rows:?}");
    }
    assert_eq!(definite(&mut kb, "xfd17.tw_qname"), ["1"]);
    assert_eq!(definite(&mut kb, "xfd17.tw_qentity"), ["1"]);
    assert_eq!(
        pattern_answer_counts(
            &mut kb,
            "xfd17.tw(xfd17.TermWrapper(x: anthill.reflect.quoted(term: xfd17.WorkItem)))"
        ),
        (1, 1),
    );
}

/// One level: `quoted(term: quoted(term: K))` is `quoted(term: K)`, so a pattern that takes the
/// quote apart reads the name, and the fact meets the goal and the query written as it is. A fact
/// written with ONE level holds the bare name, which that pattern does not meet; it is read bare.
#[test]
fn a_quote_of_a_quote_keeps_one_level() {
    let mut kb = load_kb_with(TWO_LEVELS_SRC);
    assert_eq!(
        definite(&mut kb, "xfd17.two.stored"),
        ["Witness(goal: quoted(term: K))"],
        "the inner quote is the name, and the outer stays"
    );
    assert_eq!(
        definite(&mut kb, "xfd17.two.stored2"),
        ["Witness(goal: quoted(term: K))"],
        "the same with the quote written qualified"
    );
    assert_eq!(definite(&mut kb, "xfd17.two.part"), ["K"], "a pattern takes the outer quote apart");
    assert_eq!(definite(&mut kb, "xfd17.two.goal_two"), ["1"], "the goal written as the fact is meets it");
    assert_eq!(
        pattern_answer_counts(
            &mut kb,
            "xfd17.two.held(w: xfd17.two.Witness(goal: \
             anthill.reflect.quoted(term: anthill.reflect.quoted(term: xfd17.two.K))))"
        ),
        (1, 1),
        "so does the query"
    );
    assert_eq!(
        pattern_answer_counts(
            &mut kb,
            "xfd17.two.held(w: xfd17.two.Witness(goal: anthill.reflect.quoted(term: ?c)))"
        ),
        (1, 1),
        "a query takes the quote apart as the pattern does"
    );
    assert!(
        definite(&mut kb, "xfd17.two.part1").is_empty(),
        "one level holds the bare name, which the pattern does not meet"
    );
    assert_eq!(definite(&mut kb, "xfd17.two.bare1"), ["K"], "it is read bare");
}

/// An equation keeps a quoted name QUOTED: its replacement keeps a const as its name for the
/// body it is spliced into, so a bare name there would be the const. Fired in a rule body, the
/// replacement meets the fact holding the name (CONTROL, passes either way). Spliced into an
/// operation body, the body receives the quote: INTERIM until WI-20261129-V7KRE, which stops an
/// operation body computing inside a quote, the content is computed (`quoted(term: 7)`, as on
/// 62973762d). FAILS with the quote stripped in the replacement as in a fact's head (the
/// `ConstFold::Off` condition at the rule's site backed out): `Q(pattern: 7)`, the quote lost
/// and the name evaluated, which no later fix can tell from an unquoted const.
#[test]
fn an_equation_keeps_a_quoted_name_quoted() {
    let mut kb = load_kb_with(SIMP_SRC);
    assert_eq!(definite(&mut kb, "xfd17.simp.hit2"), ["1"], "the fired replacement meets the fact");
    assert_eq!(
        definite(&mut kb, "xfd17.simp.viaop2"),
        ["Q(pattern: quoted(term: 7))"],
        "the operation body receives the quote"
    );
}

/// A quoted name meets what a reflection fact stores, the bare name: the join the stdlib
/// documents for `DeclarationMeta` ("pass the name in through a fact"), with the name written
/// bare and dotted.
#[test]
fn a_quoted_name_meets_what_reflection_stores() {
    let mut kb = load_kb_with(
        r#"
namespace xfd17.reflected
  import anthill.prelude.{Int64}
  import anthill.reflect.{Symbol, Term, quoted, DeclarationMeta}
  entity Subject(key: Int64, name: Symbol)
  entity AsTerm(name: Term)
  sort Tagged
    entity tagged
  end
  fact Subject(key: 0, name: quoted(term: Tagged.tagged))
  fact Subject(key: 1, name: quoted(term: Tagged))
  fact AsTerm(name: quoted(term: Tagged.tagged))
  rule meta_of(?k: Int64) :- Subject(key: ?k, name: ?s), DeclarationMeta(name: ?s, kind: ?, meta: ?)
  rule goal_dotted(1) :- AsTerm(name: quoted(term: Tagged.tagged))
end
"#,
    );
    assert_eq!(definite(&mut kb, "xfd17.reflected.meta_of"), ["0", "1"]);
    assert_eq!(definite(&mut kb, "xfd17.reflected.goal_dotted"), ["1"]);
}

/// A construction's field takes the reading of the slot it stands in (WI-20261127-ZMT3F), a
/// field declared `Term` included: in a computed slot `not` is `Bool.not`.
#[test]
fn a_connective_in_a_computed_slot_is_the_bool_op() {
    let mut kb = kb();
    assert_eq!(definite(&mut kb, "xfd17.computed"), ["Witness(goal: false)"]);
}

/// CONTROL, passes either way: the ticket's controls, a predicate and a literal in the field.
#[test]
fn a_predicate_and_a_literal_in_a_term_field_match() {
    let mut kb = load_kb_with(CONTROL_SRC);
    assert_eq!(definite(&mut kb, "xfd17.control.c_pred"), ["1"]);
    assert_eq!(definite(&mut kb, "xfd17.control.c_lit"), ["1"]);
}
