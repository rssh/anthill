//! WI-753 — a rule-body occurrence is BUILT FROM ITS PARSE NODE, not materialized from the
//! hash-consed term it lowered to, so every node is located at its own site.
//!
//! The defect: the rule-body walk handed some nodes to an early return that rebuilt them from
//! the lowered KB term and looked each node's location up in a table keyed by the term's
//! `TermId`. A `TermId` is hash-consed, so two IDENTICAL siblings are ONE key — both were
//! reported at the first one's offset — and a node the table missed fell back to the
//! cross-file, first-write-wins `kb.term_spans`.
//!
//! The probe is the supplier-tie refusal (WI-1012/1035), which is raised AT a rule-body method
//! call and located there: the one diagnostic that reliably reaches a node inside such a call.
//!
//! ## Back-out (measured)
//!
//! Stage 1 — the converter's METHOD CALL (`dot_apply`). With `dot_apply_expr` disconnected in
//! `build_body_atom_occurrence_inner` (the call to it replaced by `None`), the method call takes
//! the early return again and `identical_sibling_calls_are_each_located_at_their_own_site`
//! FAILS: both `get` calls carry the FIRST one's span.
//! `a_single_nested_call_is_located_at_the_call` passes either way BY DESIGN — the per-atom
//! table already located a node with no identical twin (WI-1039); it pins that the native
//! build keeps that.
//!
//! Stage 2 — a REFLECT FORM written as data (`occurrence_term(?e, if_expr(…))`, the members
//! imported: `import anthill.reflect.Expr.{if_expr, var_ref}`), built by `entity_ctor_expr`.
//! Backed out by disabling the `None if written_entity` arm:
//! `identical_reflect_pattern_children_are_each_located_at_their_own_site` FAILS — the two
//! `var_ref(name: a)` branches carry ONE span, the first's (`(209, 209)` for `(209, 240)`).
//! `a_reflect_pattern_still_reads_as_its_keyed_form` passes either way BY DESIGN — both
//! carriers take `visit_fn`'s arms — and pins that the native build keeps the reading. (The
//! form's name with only the enum imported, `import anthill.reflect.Expr`, names nothing and
//! is refused as any unknown name is: a form is its declaration, WI-20260904-FSNZ5.)
//!
//! Stage 3 — the sites that still re-derived a node from a lowered term.
//! * A TRANSFORMED child (`wrap_bare_option_value`'s `some(…)`). With
//!   `lowered_child_occurrence`'s case 2 restored to the per-subtree table materialization,
//!   `identical_children_inside_a_wrapped_value_are_each_located_at_their_own_site` FAILS
//!   (`[240, 240]` for `[240, 247]`) and `the_lowered_option_wrapper_is_located_at_the_written_value`
//!   FAILS (the wrapper at `0`, located nowhere).
//! * A written EFFECT ROW. With `lower_effect_row_aux_occ` back on the unspanned
//!   `materialize_from_handle`, `a_written_effect_row_is_located_at_its_own_site` FAILS (the
//!   first row at `0`).
//!
//! Stage 4 — the round trip and its per-atom tables are deleted; a written entity no builder
//! reads is an `unreachable!` (the full suite never reaches it). The one observable change is
//! the SYNTHESIZED bare-entity goal: with `bare_entity_goal_occurrence` back on the unspanned
//! `materialize_from_handle` (what its measured-dead table amounted to),
//! `a_bare_entity_goal_is_located_at_its_written_name` FAILS (the goal at `0`).
//! The other synthesized case, an omitted field's fill: with `entity_ctor_children`'s
//! invented slot back on the unspanned `materialize_from_handle`,
//! `an_omitted_fields_fill_is_located_at_its_constructor` FAILS (the fill at `0`).

use crate::wi1012_static_supplier_tie_test::{located, refusal};
use crate::wi1026_rule_body_spec_op_dispatch_test::{
    program, TWO_LEAF as OWN, TWO_SUPPLY as RIVAL_FACT,
};

/// The `line:col` of the `nth` (0-based) occurrence of `needle` in `src` — 1-based on both
/// axes, as `load.rs` renders a location. Panics when there are fewer, so a fixture that
/// drifts away from what the test is about fails rather than measuring something else.
fn site(src: &str, needle: &str, nth: usize) -> String {
    let mut seen = 0;
    for (i, line) in src.lines().enumerate() {
        let mut from = 0;
        while let Some(off) = line[from..].find(needle) {
            if seen == nth {
                return format!("{}:{}", i + 1, from + off + 1);
            }
            seen += 1;
            from += off + needle.len();
        }
    }
    panic!("fixture guard: occurrence {nth} of {needle:?} is not in:\n{src}")
}

/// A carrier member taking two `Int64`s, so two identical nested calls can sit side by side
/// as its arguments.
fn with_combine2(ns: &str, tail: &str) -> String {
    let leaf = format!("{OWN}    operation combine2(x: Leaf, y: Int64, z: Int64) -> Int64 = 2\n");
    program(ns, &leaf, RIVAL_FACT, tail)
}

/// The spans (`start..end` byte offsets) of every call of `method` in rule
/// `rule_qn`'s body, in source order. Read off the stored OCCURRENCES directly: the typer
/// reports only the FIRST error in a rule body, so no diagnostic can show a second sibling's
/// location (measured: two tie-refused calls in one body yield one refusal).
fn dot_call_spans(src: &str, rule_qn: &str, method: &str) -> Vec<(u32, u32)> {
    use anthill_core::kb::node_occurrence::{for_each_child, Expr, NodeOccurrence};
    use std::rc::Rc;
    let kb = crate::common::load_kb_with(src);
    let sym = kb
        .try_resolve_symbol(rule_qn)
        .unwrap_or_else(|| panic!("symbol {rule_qn} not found"));
    let rid = *kb
        .rules_by_functor(sym)
        .first()
        .unwrap_or_else(|| panic!("no rule for {rule_qn}"));
    let mut out = Vec::new();
    let mut stack: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).iter().rev().cloned().collect();
    while let Some(n) = stack.pop() {
        if let Some(e) = n.as_expr() {
            // The typer lowers a resolved method call to the plain application
            // (`leaf().get()` is stored as `get(leaf)`), keeping the call's node and span;
            // either spelling is the call.
            let called = match e {
                Expr::DotApply { name, .. } => Some(*name),
                Expr::Apply { functor, .. } => Some(*functor),
                _ => None,
            };
            if called.is_some_and(|f| kb.local_name_of(f) == method) {
                out.push((n.span.span.start, n.span.span.end));
            }
            let mut kids = Vec::new();
            for_each_child(e, |c| kids.push(Rc::clone(c)));
            stack.extend(kids.into_iter().rev());
        }
    }
    out.sort();
    out
}

/// THE CASE. `leaf().get()` written TWICE inside one rule-body method call is ONE hash-consed
/// term, so the materializer's table located both at the first. Built from the parse node,
/// each call is its own node with its own span.
#[test]
fn identical_sibling_calls_are_each_located_at_their_own_site() {
    let src = r#"namespace test.wi753.siblings
  import anthill.prelude.Int64

  sort Leaf
    import anthill.prelude.Int64
    entity leaf
    operation get(x: Leaf) -> Int64 = 7
    operation combine2(x: Leaf, y: Int64, z: Int64) -> Int64 = 2
  end

  rule answer(?r) :- leaf().combine2(leaf().get(), leaf().get(), ?r)
end
"#;
    let spans = dot_call_spans(src, "test.wi753.siblings.answer", "get");
    let at = |nth: usize| {
        let (line, col) = site(src, "leaf().get()", nth)
            .split_once(':')
            .map(|(l, c)| (l.parse::<usize>().unwrap(), c.parse::<usize>().unwrap()))
            .unwrap();
        let line_start: usize = src.lines().take(line - 1).map(|l| l.len() + 1).sum();
        (line_start + col - 1) as u32
    };
    assert_eq!(spans.len(), 2, "two `get` calls in the body: {spans:?}");
    assert_eq!(
        (spans[0].0, spans[1].0),
        (at(0), at(1)),
        "each identical call starts at its OWN offset, not both at the first: {spans:?}"
    );
}

/// CONTROL, passes either way: a single nested call is located at the call — the native build
/// must not lose what the per-atom table already gave (WI-1039).
#[test]
fn a_single_nested_call_is_located_at_the_call() {
    let ns = "test.wi753.single";
    let src = with_combine2(ns, "  rule answer(?r) :- leaf().combine2(leaf().describe(), 1, ?r)\n");
    let msg = refusal(&src);
    assert_eq!(
        located(&msg).0,
        site(&src, "leaf().describe()", 0),
        "the refusal must name the nested call: {msg}"
    );
}


/// Every `Expr::If` in rule `rule_qn`'s body, as `(cond, then, else)` spans.
fn if_spans(src: &str, rule_qn: &str) -> Vec<[(u32, u32); 3]> {
    use anthill_core::kb::node_occurrence::{for_each_child, Expr, NodeOccurrence};
    use std::rc::Rc;
    let kb = crate::common::load_kb_with(src);
    let sym = kb
        .try_resolve_symbol(rule_qn)
        .unwrap_or_else(|| panic!("symbol {rule_qn} not found"));
    let rid = *kb
        .rules_by_functor(sym)
        .first()
        .unwrap_or_else(|| panic!("no rule for {rule_qn}"));
    let sp = |n: &Rc<NodeOccurrence>| (n.span.span.start, n.span.span.end);
    let mut out = Vec::new();
    let mut stack: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
    while let Some(n) = stack.pop() {
        if let Some(e) = n.as_expr() {
            if let Expr::If { condition, then_branch, else_branch } = e {
                out.push([sp(condition), sp(then_branch), sp(else_branch)]);
            }
            for_each_child(e, |c| stack.push(Rc::clone(c)));
        }
    }
    out
}

/// The pattern, the reflect form's members imported; each child must be located at its own
/// site.
const REFLECT_PATTERNS: [&str; 1] = [
    r#"namespace test.wi753.reflect
  import anthill.reflect.{NodeOccurrence, occurrence_term}
  import anthill.reflect.Expr.{if_expr, var_ref}

  rule probe(?e: NodeOccurrence) :- occurrence_term(?e, if_expr(cond: ?c, then_branch: var_ref(name: a), else_branch: var_ref(name: a)))
end
"#,
];

fn offset(src: &str, needle: &str, nth: usize) -> u32 {
    src.match_indices(needle)
        .nth(nth)
        .unwrap_or_else(|| panic!("fixture guard: occurrence {nth} of {needle:?}"))
        .0 as u32
}

/// THE CASE. The two `var_ref(name: a)` branches are one hash-consed term; built from the
/// parse node, each branch is located at its own site.
#[test]
fn identical_reflect_pattern_children_are_each_located_at_their_own_site() {
    for src in REFLECT_PATTERNS {
        let ifs = if_spans(src, "test.wi753.reflect.probe");
        assert_eq!(ifs.len(), 1, "the pattern reads as one `if`: {ifs:?}\n{src}");
        let [_, then_b, else_b] = ifs[0];
        let needle = "var_ref(name: a)";
        assert_eq!(
            (then_b.0, else_b.0),
            (offset(src, needle, 0), offset(src, needle, 1)),
            "each identical branch starts at its OWN offset: {ifs:?}\n{src}"
        );
    }
}

/// CONTROL, passes either way: the written `if_expr(…)` still reads as the keyed `if`
/// occurrence — the native build keeps `visit_fn`'s reading.
#[test]
fn a_reflect_pattern_still_reads_as_its_keyed_form() {
    for src in REFLECT_PATTERNS {
        let ifs = if_spans(src, "test.wi753.reflect.probe");
        assert_eq!(ifs.len(), 1, "the pattern reads as one `if`: {ifs:?}\n{src}");
        assert_eq!(ifs[0][0].0, offset(src, "?c", 0), "cond at its site: {ifs:?}\n{src}");
    }
}

/// A RECEIVER BRACKET ON A REFLECT FORM IS STILL REFUSED, NOT DROPPED. A form with no
/// field schema (`proof_stmt`) takes the generic native build and is re-read at the tail
/// into the keyed occurrence, which has no receiver-type slot — so that build must leave the
/// bracket UNCONSUMED for `check_unconsumed_recv_types` to report, as it did when the node
/// took the round trip. MEASURED: with the generic build's `recv_type` gate removed (always
/// `build_recv_type`), the "not read here" refusal is gone. Found by `/code-review`.
#[test]
fn a_receiver_bracket_on_a_reflect_form_is_refused() {
    let src = r#"namespace test.wi753.bracket
  import anthill.prelude.{Int64, PartialEq}
  import anthill.prelude.PartialEq.{eq}
  import anthill.reflect.{Expr}
  import anthill.reflect.Expr.{proof_stmt}

  rule probe(?v: Int64) :- eq(?v, Expr[T = Int64].proof_stmt(target: ?x))
end
"#;
    let errs = crate::common::load_errors_of(src);
    assert!(
        errs.iter()
            .any(|e| e.contains("not read here") && e.contains("Expr.proof_stmt")),
        "the bracket must be refused, not dropped: {errs:#?}"
    );
}

/// A user operation NAMED like a form (`apply`) is an ordinary call (WI-20260904-FSNZ5): its
/// bracket is read as its renamed twin's is, and both are refused for the parameter `Bx`
/// does not declare. Before, `apply` alone was read as the reflect form, refused "not read
/// here" and "got 0 arguments". MEASURED: with `ReflectForm::of` keying by last segment
/// again, the `apply` row fails.
#[test]
fn a_receiver_bracket_on_a_call_named_like_a_form_reads_as_its_twins() {
    for name in ["apply", "applz"] {
        let src = r#"namespace test.wi753.bracket
  import anthill.prelude.{Int64, PartialEq}
  import anthill.prelude.PartialEq.{eq}

  sort Bx
    import anthill.prelude.Int64
    entity bx
    operation @(x: Bx) -> Int64 = 1
  end

  rule probe(?v: Int64) :- eq(?v, Bx[T = Int64].@(bx()))
end
"#
        .replace('@', name);
        let errs = crate::common::load_errors_of(&src);
        assert_eq!(errs.len(), 1, "{name}: {errs:#?}");
        assert!(
            errs[0].contains("has no type parameter named 'T'"),
            "{name}: {errs:#?}"
        );
    }
}

/// Every node under rule `rule_qn`'s body whose `Expr::Apply` functor is locally `name`, as
/// `start..end` spans in source order.
fn apply_spans(src: &str, rule_qn: &str, name: &str) -> Vec<(u32, u32)> {
    use anthill_core::kb::node_occurrence::{for_each_child, Expr, NodeOccurrence};
    use std::rc::Rc;
    let kb = crate::common::load_kb_with(src);
    let sym = kb
        .try_resolve_symbol(rule_qn)
        .unwrap_or_else(|| panic!("symbol {rule_qn} not found"));
    let rid = *kb
        .rules_by_functor(sym)
        .first()
        .unwrap_or_else(|| panic!("no rule for {rule_qn}"));
    let mut out = Vec::new();
    let mut stack: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
    while let Some(n) = stack.pop() {
        if let Some(e) = n.as_expr() {
            let f = match e {
                Expr::Apply { functor, .. } | Expr::Constructor { name: functor, .. } => Some(*functor),
                _ => None,
            };
            if f.is_some_and(|f| kb.local_name_of(f) == name) {
                out.push((n.span.span.start, n.span.span.end));
            }
            for_each_child(e, |c| stack.push(Rc::clone(c)));
        }
    }
    out.sort();
    out
}

/// A bare value written at an `Option[..]` field is LOWERED to `some(value)` — a wrapper the
/// author never wrote — and the value inside it is a child of its own.
const WRAPPED: &str = r#"namespace test.wi753.wrapped
  import anthill.prelude.{Int64, Option}

  operation sq(n: Int64) -> Int64 = n * n
  operation pair2(a: Int64, b: Int64) -> Int64 = a + b
  entity bo(v: Option[T = Int64])

  rule probe(?x: bo) :- ?x = bo(v: pair2(sq(1), sq(1)))
end
"#;

/// STAGE 3 — THE CASE. Two identical calls inside a WRAPPED child are one hash-consed term;
/// built from the parse node and spliced under the wrapper, each is at its own site.
#[test]
fn identical_children_inside_a_wrapped_value_are_each_located_at_their_own_site() {
    let spans = apply_spans(WRAPPED, "test.wi753.wrapped.probe", "sq");
    assert_eq!(
        spans.iter().map(|s| s.0).collect::<Vec<_>>(),
        vec![offset(WRAPPED, "sq(1)", 0), offset(WRAPPED, "sq(1)", 1)],
        "each identical call starts at its OWN offset: {spans:?}"
    );
}

/// STAGE 3 — THE WRAPPER IS LOCATED AT THE VALUE IT WRAPS. It has no parse node, so the only
/// honest site is the written value's; before, it fell to the cross-file `term_spans`.
#[test]
fn the_lowered_option_wrapper_is_located_at_the_written_value() {
    let wraps = apply_spans(WRAPPED, "test.wi753.wrapped.probe", "some");
    let value = offset(WRAPPED, "pair2(sq(1), sq(1))", 0);
    assert_eq!(
        wraps.iter().map(|s| s.0).collect::<Vec<_>>(),
        vec![value],
        "one `some` wrapper, at the written value: {wraps:?}"
    );
}

/// STAGE 3 — A WRITTEN EFFECT ROW IS LOCATED WHERE IT IS WRITTEN. The row `{}` is lowered to
/// the canonical interned `effects_rows(…)` term, which is its identity by design; what it
/// must not take is that term's location — `term_spans` is first-write-wins over one id
/// shared by every `{}` in the KB, so a second written row reported the first one's site.
#[test]
fn a_written_effect_row_is_located_at_its_own_site() {
    use anthill_core::kb::node_occurrence::Expr;
    let src = r#"namespace test.wi753.row
  import anthill.prelude.{Int64, Stream}

  rule first(?c) :- Stream[T = Int64, E = {}]
  rule second(?c) :- Stream[T = Int64, E = {}]
end
"#;
    let kb = crate::common::load_kb_with(src);
    for (nth, rule) in ["first", "second"].into_iter().enumerate() {
        let sym = kb
            .try_resolve_symbol(&format!("test.wi753.row.{rule}"))
            .unwrap_or_else(|| panic!("rule {rule} not found"));
        let rid = kb.rules_by_functor(sym)[0];
        let atom = &kb.rule_body_nodes(rid)[0];
        let Some(Expr::Apply { named_args, .. }) = atom.as_expr() else {
            panic!("{rule}: the body atom is an application: {atom:?}")
        };
        let row = named_args
            .iter()
            .find(|(k, _)| kb.local_name_of(*k) == "E")
            .unwrap_or_else(|| panic!("{rule}: the `E` binding is carried"))
            .1
            .clone();
        assert_eq!(
            row.span.span.start,
            offset(src, "{}", nth),
            "{rule}: the row is located at its own `{{}}`"
        );
    }
}

/// STAGE 4 — A BARE ENTITY GOAL IS LOCATED AT ITS WRITTEN NAME. `:- acct` is §8.3's
/// all-fields-fresh pattern, a constructor the loader SYNTHESIZES — no parse node below the
/// name, so it is materialized from its term; it must be located at the name, not through
/// `term_spans` (first-write-wins over the one term every bare `acct` shares).
#[test]
fn a_bare_entity_goal_is_located_at_its_written_name() {
    let src = r#"namespace test.wi753.bare
  import anthill.prelude.Int64

  entity acct(n: Int64)
  fact acct(n: 1)

  rule first(1) :- acct
  rule second(1) :- acct
end
"#;
    let kb = crate::common::load_kb_with(src);
    for (nth, rule) in ["first", "second"].into_iter().enumerate() {
        let sym = kb
            .try_resolve_symbol(&format!("test.wi753.bare.{rule}"))
            .unwrap_or_else(|| panic!("rule {rule} not found"));
        let rid = kb.rules_by_functor(sym)[0];
        let goal = &kb.rule_body_nodes(rid)[0];
        assert_eq!(
            goal.span.span.start,
            offset(src, ":- acct", nth) + 3,
            "{rule}: the goal is located at its own `acct`: {goal:?}"
        );
    }
}

/// THE OTHER SYNTHESIZED CASE — AN OMITTED FIELD'S FILL IS LOCATED AT ITS CONSTRUCTOR. The
/// fresh var `complete_named_slots` invents for `m` has no parse node; the constructor that
/// omitted it is the only written site it has.
#[test]
fn an_omitted_fields_fill_is_located_at_its_constructor() {
    use anthill_core::kb::node_occurrence::Expr;
    let src = r#"namespace test.wi753.fill
  import anthill.prelude.Int64

  entity pt(n: Int64, m: Int64)
  fact pt(n: 1, m: 2)

  rule probe(1) :- pt(n: 1)
end
"#;
    let kb = crate::common::load_kb_with(src);
    let sym = kb.try_resolve_symbol("test.wi753.fill.probe").expect("probe");
    let rid = kb.rules_by_functor(sym)[0];
    let goal = &kb.rule_body_nodes(rid)[0];
    let fill = match goal.as_expr() {
        Some(Expr::Apply { named_args, .. }) | Some(Expr::Constructor { named_args, .. }) => {
            named_args
                .iter()
                .find(|(k, _)| kb.local_name_of(*k) == "m")
                .map(|(_, n)| n.clone())
                .unwrap_or_else(|| panic!("the omitted `m` is filled: {goal:?}"))
        }
        other => panic!("the goal is the constructor: {other:?}"),
    };
    assert_eq!(
        fill.span.span.start,
        offset(src, "pt(n: 1)", 0),
        "the invented `m` is located at the constructor that omitted it: {fill:?}"
    );
}
