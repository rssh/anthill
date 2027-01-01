//! WI-20261129-ZY2BQ — `=` over two maps is decided by their ENTRIES, wherever the maps come
//! from: a running map an operation built, the `put` chain a fact holds, the chain
//! `decode_value` reads. Equal where they hold the same keys mapped to equal values (the
//! order the keys were put in is no part of it, and a later `put` of a key shadows the
//! earlier); unequal where a key is missing or maps to another value.
//!
//! Two halves, decided with the user (2026-12-01):
//!
//! - `Map`'s equality is written in `map.anthill`, in its provision `provides PartialEq[T =
//!   Map[K = K, V = V]] :- PartialEq[T = V]`, as `SortedSet`'s is: the sizes first, then every
//!   entry of one map looked up in the other. A map whose values have no equality has none.
//!   It replaced a body-less `eq` nothing implemented, which the typer refused to compare
//!   through (WI-650).
//! - A stored map — a fact's, a decoded one — CARRIES ITS TYPE: its chain starts from
//!   `Map.empty[K = String, V = Int64]()`, so wherever an operation meets the chain it is
//!   evaluated into a running map keyed through `K`'s `Hash` (the resolver reads the call's
//!   bracket, `reduce_op_value`). A fact writes the bracket; a bare `Map.empty()` there, which
//!   on a stored term is a name nothing runs, is refused at load, naming the bracket.
//!
//! The back-outs at each row were MEASURED, one at a time, on a binary of this file,
//! `map_eq_error_test` and `wi839_call_bracket_channel_test` (43 rows). Named there:
//! - (P) `map.anthill`'s `PartialEq` provision back to the body-less `eq`: every row whose
//!   fixture compares two maps fails, the fixture refused at load (`Eq[Map] declared but
//!   unimplemented`) — this file's `SRC` among them. Since WI-20261201-TX62Q the LIBRARY is
//!   refused instead, at `Map.eq`'s declaration (the host makes `Map`'s values, so no
//!   provider can supply it), and every row of this file with it — MEASURED 2026-12-02;
//! - (R) the resolver ignoring a call's bracket (`bracket_requirement_slots`);
//! - (M) the materializer reading a stored call's bracket as an argument (`push_unknown_fn`);
//! - (C) the reader writing a bare `empty` (`map_empty_at`);
//! - (L) the loader's refusal of a bare `Map.empty()` in a fact (`fact_call_bracket`);
//! - (T) the fact typer's bracket check (`stored_call_bracket_instances`);
//! - (N) the loader storing a bracket as written (`canonical_bracket`).
use anthill_core::eval::{Interpreter, Value};
use anthill_core::kb::execute::{ExecuteOptions, Refutation};
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::load::QueryPattern;
use anthill_core::kb::node_occurrence::{for_each_child, Expr};
use anthill_core::kb::term::{Term, TermId, Var, VarId};
use anthill_core::kb::KnowledgeBase;
use anthill_core::persistence::print::TermPrinter;
use anthill_core::persistence::term_ser::{self, CodecOptions};
use smallvec::SmallVec;

use crate::common::{interp_for, load_errors_of, query_goals};

const SRC: &str = r#"
namespace test.zy
  import anthill.prelude.{Map, String, Int64, Bool}

  entity HoldsM(tag: String, m: Map[K = String, V = Int64])
  fact HoldsM(tag: "ab", m: Map.put(Map.put(Map.empty[K = String, V = Int64](), "a", 1), "b", 2))
  fact HoldsM(tag: "ba", m: Map.put(Map.put(Map.empty[K = String, V = Int64](), "b", 2), "a", 1))
  fact HoldsM(tag: "a1", m: Map.put(Map.empty[K = String, V = Int64](), "a", 1))
  fact HoldsM(tag: "a2", m: Map.put(Map.empty[K = String, V = Int64](), "a", 2))
  -- `a` put twice: the later `put` shadows the earlier, so this is the map `ab` is.
  fact HoldsM(tag: "sh", m: Map.put(Map.put(Map.put(Map.empty[K = String, V = Int64](), "a", 7), "b", 2), "a", 1))

  entity Priced(m: Map[K = String, V = Int64])

  operation ab() -> Map[K = String, V = Int64] = Map.put(Map.put(Map.empty(), "a", 1), "b", 2)
  operation ba() -> Map[K = String, V = Int64] = Map.put(Map.put(Map.empty(), "b", 2), "a", 1)
  operation a2() -> Map[K = String, V = Int64] = Map.put(Map.empty(), "a", 2)
  operation sameAbBa() -> Bool = ab() = ba()
  operation sameAbA2() -> Bool = ab() = a2()
  operation differAbA2() -> Bool = ab() != a2()
  operation pricedSame() -> Bool = Priced(m: ab()) = Priced(m: ba())
  operation pricedSameA2() -> Bool = Priced(m: ab()) = Priced(m: a2())

  rule sameAs(?t: String, ?u: String) :- HoldsM(tag: ?t, m: ?a), HoldsM(tag: ?u, m: ?b), ?a = ?b
  rule asBuilt(?t: String) :- HoldsM(tag: ?t, m: ?a), ?a = ab()
  rule sized(?t: String, ?n) :- HoldsM(tag: ?t, m: ?a), Map.size(?a) <=> ?n
end
"#;

fn interp() -> Interpreter {
    interp_for(SRC)
}

fn call_bool(interp: &mut Interpreter, op: &str) -> bool {
    match interp.call(&format!("test.zy.{op}"), &[]).map(|h| h.value) {
        Ok(Value::Bool(b)) => b,
        other => panic!("`{op}` answers a Bool, got {other:?}"),
    }
}

/// The definite answers of the typed query `patterns`, each its named variables' values,
/// printed; a conditional one fails the row.
fn definite(kb: &mut KnowledgeBase, patterns: &[&str]) -> Vec<String> {
    let goals = query_goals(kb, patterns);
    let mut vars: Vec<(String, VarId)> = Vec::new();
    let mut stack: Vec<QueryPattern> =
        (0..goals.len()).map(|i| goals.occurrence(i).cloned().expect("a typed goal")).collect();
    while let Some(n) = stack.pop() {
        let Some(expr) = n.as_expr() else { continue };
        if let Expr::Var(Var::Global(vid)) = expr {
            let name = kb.local_name_of(vid.name()).to_string();
            if !vars.iter().any(|(_, v)| v == vid) {
                vars.push((name, *vid));
            }
        }
        for_each_child(expr, |c| stack.push(c.clone()));
    }
    vars.sort_by(|a, b| a.0.cmp(&b.0));
    let mut out = Vec::new();
    for s in kb.resolve_typed(&goals, &ResolveConfig::default()) {
        assert!(s.is_definite(), "{patterns:?}: every answer is definite");
        let binds: Vec<String> = vars
            .iter()
            .filter(|(name, _)| name != "m")
            .map(|(name, vid)| {
                let val = kb.reify_value(&Value::Var(Var::Global(*vid)), &s.subst);
                format!("{name}={}", TermPrinter::new(kb).print_value(&val))
            })
            .collect();
        out.push(binds.join(","));
    }
    out.sort();
    out
}

fn map_type(kb: &mut KnowledgeBase) -> TermId {
    term_ser::type_from_text(kb, "anthill.prelude.Map[K = anthill.prelude.String, V = anthill.prelude.Int64]")
        .expect("the map type")
}

fn decode(kb: &mut KnowledgeBase, ty: TermId, json: &str) -> TermId {
    let json: serde_json::Value = serde_json::from_str(json).expect("json");
    term_ser::decode_value(kb, &json, &ty, CodecOptions::default()).unwrap_or_else(|e| panic!("`{json}`: {e}"))
}

/// The goal `PartialEq.eq(a, b)`, built term to term, run as anthill-traces runs it: a
/// `pattern_query` through the typed execute, read as a refutation — `"answered"`, `"refuted"`,
/// or why it is neither.
fn eq_verdict(kb: &mut KnowledgeBase, a: TermId, b: TermId) -> String {
    let eq = kb.try_resolve_symbol("anthill.prelude.PartialEq.eq").expect("PartialEq.eq");
    let goal = kb.alloc(Term::Fn {
        functor: eq,
        pos_args: SmallVec::from_slice(&[a, b]),
        named_args: SmallVec::new(),
    });
    let pq = kb.try_resolve_symbol("anthill.reflect.LogicalQuery.pattern_query").expect("pattern_query");
    let q = Value::Entity {
        functor: pq,
        pos: Vec::new().into(),
        named: vec![(kb.intern("term"), Value::term(goal))].into(),
    };
    match kb.refute_typed_logical_query_with(&q, &ExecuteOptions::default()) {
        Err(e) => format!("refused: {e}"),
        Ok(outcome) => match outcome.verdict {
            Refutation::Answered(_) => "answered".to_string(),
            Refutation::Refuted(_) => "refuted".to_string(),
            Refutation::Undecided(u) => format!("undecided: {u:?}"),
        },
    }
}

/// Two running maps an operation built: equal by their entries, in either order of puts;
/// unequal where a key maps to another value; `!=` the negation.
///
/// FAILS WHEN BACKED OUT: (P). Passes under the others, which are about stored maps.
#[test]
fn two_running_maps_are_equal_by_their_entries() {
    let mut interp = interp();
    assert!(call_bool(&mut interp, "sameAbBa"), "the same entries, put in two orders");
    assert!(!call_bool(&mut interp, "sameAbA2"), "`a` maps to 1 and to 2");
    assert!(call_bool(&mut interp, "differAbA2"));
}

/// DONE WHEN (4): an entity with a `Map` field has the equality an entity with a `List`
/// field derives, and `=` over two of its values answers as `=` over their maps.
///
/// FAILS WHEN BACKED OUT: (P) — `Priced` derives no `PartialEq`, and its `=` is refused at load.
#[test]
fn an_entity_with_a_map_field_derives_equality() {
    let mut interp = interp();
    assert!(call_bool(&mut interp, "pricedSame"));
    assert!(!call_bool(&mut interp, "pricedSameA2"));
}

/// The chains facts hold, compared in a rule body: the five maps fall into three classes —
/// `ab`, `ba` and `sh` one map (two orders, and a shadowed `put`), `a1` and `a2` each their own.
///
/// FAILS WHEN BACKED OUT: (R) and (M) — `empty` runs with no `Hash`, and every comparison
/// faults; (P).
#[test]
fn facts_maps_are_equal_by_their_entries() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let got = definite(kb, &["test.zy.sameAs(?t, ?u)"]);
    let mut want: Vec<String> = Vec::new();
    for class in [&["ab", "ba", "sh"][..], &["a1"], &["a2"]] {
        for t in class {
            for u in class {
                want.push(format!("t=\"{t}\",u=\"{u}\""));
            }
        }
    }
    want.sort();
    assert_eq!(got, want);
}

/// DONE WHEN (1), the ticket's first measurement: over a fact's map, `HoldsM(m: ?m) &
/// PartialEq.eq(?m, ?m)` answers definitely, with no fault.
///
/// FAILS WHEN BACKED OUT: (R) and (M) — faulted, "`Map.empty` has no `Hash` instance of its key
/// type"; (P).
#[test]
fn a_facts_map_is_equal_to_itself() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let got = definite(kb, &["test.zy.HoldsM(tag: \"ab\", m: ?m)", "anthill.prelude.PartialEq.eq(?m, ?m)"]);
    assert_eq!(got.len(), 1, "{got:?}");
}

/// DONE WHEN (1), the second measurement: a written query over two maps, each built by the
/// query's own calls, answers definitely — true over the same entries, no answer over others.
///
/// FAILS WHEN BACKED OUT: (P). The maps here are built by the query's own typed calls, so the
/// stored-map back-outs pass it.
#[test]
fn a_written_query_compares_two_maps() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let put = "anthill.prelude.Map.put";
    let empty = "anthill.prelude.Map.empty()";
    assert_eq!(definite(kb, &[&format!("{put}({empty}, \"a\", 1) = {put}({empty}, \"a\", 1)")]).len(), 1);
    assert!(definite(kb, &[&format!("{put}({empty}, \"a\", 1) = {put}({empty}, \"a\", 2)")]).is_empty());
}

/// DONE WHEN (3): a running map, built by an operation body, against the same entries read as a
/// fact's chain answers true — `?a = ab()` holds for `ab`, `ba` and `sh`, the three facts whose
/// map `ab()` is.
///
/// FAILS WHEN BACKED OUT: (R) and (M) — faulted at every fact; (P).
#[test]
fn a_running_map_equals_a_chain_of_its_entries() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    assert_eq!(
        definite(kb, &["test.zy.asBuilt(?t)"]),
        vec!["t=\"ab\"", "t=\"ba\"", "t=\"sh\""]
    );
}

/// Every operation meets a fact's chain as the map it spells, not only `=`: `Map.size` in a rule
/// body counts the entries, the shadowed `put` once.
///
/// FAILS WHEN BACKED OUT: (R) and (M) — `size` faults on every chain; (P), the fixture.
#[test]
fn an_operation_meets_a_facts_map_as_its_entries() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    assert_eq!(
        definite(kb, &["test.zy.sized(?t, ?n)"]),
        vec!["n=1,t=\"a1\"", "n=1,t=\"a2\"", "n=2,t=\"ab\"", "n=2,t=\"ba\"", "n=2,t=\"sh\""]
    );
}

/// DONE WHEN (1) and (2), the third measurement — anthill-traces' own route: two maps
/// `decode_value` reads at `Map[K = String, V = Int64]`, compared by the goal `PartialEq.eq(a,
/// b)` built term to term and run as a `pattern_query` through the typed execute. The same
/// entries in two orders, and a map with itself: answered. `[["a", 1]]` against `[["a", 2]]`
/// and against `[["a", 1], ["b", 2]]`: refuted — a definite no, not an undecided one.
///
/// FAILS WHEN BACKED OUT: (C) and (M); (P). PASSES under (R), by construction: the typed
/// execute types the goal, the decoded chain in it, and the typer gives the bracketed `empty`
/// its dictionary as it gives a written call's — the resolver's own reading of the bracket is
/// for a chain no typer saw, a fact's bound to a variable.
#[test]
fn decoded_maps_compare_by_their_entries() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let ty = map_type(kb);
    let ab = decode(kb, ty, r#"[["a", 1], ["b", 2]]"#);
    let ba = decode(kb, ty, r#"[["b", 2], ["a", 1]]"#);
    let a1 = decode(kb, ty, r#"[["a", 1]]"#);
    let a2 = decode(kb, ty, r#"[["a", 2]]"#);
    assert_eq!(eq_verdict(kb, ab, ba), "answered");
    assert_eq!(eq_verdict(kb, ab, ab), "answered");
    assert_eq!(eq_verdict(kb, a1, a2), "refuted");
    assert_eq!(eq_verdict(kb, a1, ab), "refuted");
}

/// DONE WHEN (4), through the decoder: two `Priced` values read at `Priced`, whose maps hold
/// the same entries in two orders, are equal; with another value at `a`, not.
///
/// FAILS WHEN BACKED OUT: (P) — `Priced` provides no `PartialEq`, as the ticket measured; (C) and
/// (M).
#[test]
fn decoded_entities_with_a_map_field_compare_by_their_maps() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let ty = term_ser::type_from_text(kb, "test.zy.Priced").expect("Priced");
    let p_ab = decode(kb, ty, r#"{"Priced": {"m": [["a", 1], ["b", 2]]}}"#);
    let p_ba = decode(kb, ty, r#"{"Priced": {"m": [["b", 2], ["a", 1]]}}"#);
    let p_a2 = decode(kb, ty, r#"{"Priced": {"m": [["a", 2]]}}"#);
    assert_eq!(eq_verdict(kb, p_ab, p_ba), "answered");
    assert_eq!(eq_verdict(kb, p_ab, p_a2), "refuted");
}

/// The map a fact writes and the one `decode_value` reads at the field's type are ONE term:
/// both carry the same bracket, built by one builder (`stored_bracket_slot`), and a positional
/// bracket in the fact is stored named.
///
/// FAILS WHEN BACKED OUT: (N) — the fact's `[String, Int64]` is a different term from the decoded
/// `[K = String, V = Int64]`; (C).
#[test]
fn a_facts_map_and_a_decoded_one_are_one_term() {
    let src = r#"
namespace test.zy1
  import anthill.prelude.{Map, String, Int64}
  entity Held(m: Map[K = String, V = Int64])
  fact Held(m: Map.put(Map.empty[String, Int64](), "a", 1))
end
"#;
    let mut interp = interp_for(src);
    let kb = interp.kb_mut();
    let held = kb.try_resolve_symbol("test.zy1.Held").expect("Held");
    let rid = kb.rules_by_functor(held)[0];
    let fact = kb.rule_head(rid);
    let m = anthill_core::kb::term_view::TermView::named_field(&fact, kb, "m")
        .and_then(|v| v.as_term_id())
        .expect("the fact's map");
    let ty = map_type(kb);
    assert_eq!(decode(kb, ty, r#"[["a", 1]]"#), m);
    assert_eq!(
        TermPrinter::new(kb).print_value(&Value::term(m)),
        "put(empty[K = String, V = Int64](), \"a\", 1)"
    );
}

/// A fact's map says the type it is made at. A bare `Map.empty()` there is refused, naming the
/// bracket: on a stored term it is the name `empty`, which nothing runs. And a bracket that
/// says something else is refused: a key type the field does not have, a parameter `Map.empty`
/// does not have, `K` without `V`, a `K` with no `Hash`, a key the bracket's `K` is not.
///
/// FAILS WHEN BACKED OUT: (L) — the bare row loads; (T) — the bracket rows load.
#[test]
fn a_facts_map_names_its_type() {
    let fixture = |fact: &str| {
        format!(
            "namespace test.zy2\n  import anthill.prelude.{{Map, String, Int64, TotalFloat}}\n  \
             entity Held(m: Map[K = String, V = Int64])\n  {fact}\nend\n"
        )
    };
    let refused = |fact: &str, says: &str| {
        let errs = load_errors_of(&fixture(fact));
        assert!(errs.iter().any(|e| e.contains(says)), "`{fact}`: want `{says}`, got {errs:?}");
    };
    refused(
        r#"fact Held(m: Map.put(Map.empty(), "a", 1))"#,
        "write the types it is made at: `anthill.prelude.Map.empty[K = …, V = …]()`",
    );
    refused(
        r#"fact Held(m: Map.put(Map.empty[K = Int64, V = Int64](), "a", 1))"#,
        "expected Map[K = String, V = Int64], got Map[K = Int64, V = Int64]",
    );
    refused(
        r#"fact Held(m: Map.put(Map.empty[Q = String, V = Int64](), "a", 1))"#,
        "`Q`, which names no type parameter of it",
    );
    refused(
        r#"fact Held(m: Map.put(Map.empty[K = String](), "a", 1))"#,
        "leaves its result `Map[K = String, V = ?_]` open",
    );
    refused(
        r#"fact Held(m: Map.put(Map.empty[K = String, V = Int64](), 3, 1))"#,
        "got Map[K = String, V = Int64]",
    );
    // The controls: the same facts, written right, load.
    for fact in [
        r#"fact Held(m: Map.put(Map.empty[K = String, V = Int64](), "a", 1))"#,
        r#"fact Held(m: Map.empty[K = String, V = Int64]())"#,
        r#"fact Held(m: Map.put(Map.empty[String, Int64](), "a", 1))"#,
    ] {
        let errs = load_errors_of(&fixture(fact));
        assert!(errs.is_empty(), "`{fact}` loads: {errs:?}");
    }
}

/// What is no map a fact stores is not held to the bracket: a quoted `Map.empty()` (a quote of a
/// bare name is the name), the side of an equation fact (a rewrite pattern, spliced where it
/// fires), and a call whose other parameters only a nested call's result fixes — `put[K =
/// String]` over a bracketed `empty` and a value that is a call, its `V` fixed once they are
/// typed.
///
/// FAILS WHEN BACKED OUT, each MEASURED alone (the three cases /code-review raised): the loader
/// reading a quote's content as a stored call (`in_quoted_term`) and an equation fact's sides
/// as stored data (`parse_equation_rhs`), each refused as a bare `Map.empty()` in a fact; the
/// fit read before the call's arguments, `put` refused as leaving `Map[K = String, V = ?_]`
/// open.
#[test]
fn what_is_no_stored_map_is_not_held_to_the_bracket() {
    let src = r#"
namespace test.zy5
  import anthill.prelude.{Map, String, Int64}
  import anthill.reflect.{Term, quoted}
  entity Held(m: Map[K = String, V = Int64])
  entity Q(pattern: Term)
  fact Q(pattern: quoted(term: Map.empty()))
  fact Held(m: Map.put[K = String](Map.empty[K = String, V = Int64](), "a", Int64.add(1, 2)))
  operation clear(m: Map[K = String, V = Int64]) -> Map[K = String, V = Int64]
  fact clear(?m) <=> Map.empty() @[simp]
end
"#;
    let errs = load_errors_of(src);
    assert!(errs.is_empty(), "{errs:?}");
}

/// A bracket at which `Map.empty`'s requirement has no provider is refused at load: `K =
/// Float` has no `Hash` (IEEE `nan != nan`).
///
/// FAILS WHEN BACKED OUT: (T) — it loads, and `empty` faults wherever an operation meets the map.
#[test]
fn a_bracket_whose_key_has_no_hash_is_refused() {
    let src = r#"
namespace test.zy3
  import anthill.prelude.{Map, Float, Int64}
  entity Held(n: Int64)
  fact Held(n: Map.size(Map.empty[K = Float, V = Int64]()))
end
"#;
    let errs = load_errors_of(src);
    assert!(
        errs.iter().any(|e| e.contains("requirements resolve") && e.contains("Hash[T = anthill.prelude.Float]")),
        "{errs:?}"
    );
}

/// A map whose values have no equality has none: `Map`'s `PartialEq` is provided where `V`'s is.
/// A map of functions compared with `=` is refused at load.
///
/// Refused either way; what moved is the reason, which the row asserts. FAILS WHEN BACKED OUT:
/// (P) — refused as `Eq[Map] declared but unimplemented`, not by the provision's condition;
/// since WI-20261201-TX62Q, the library refused at `Map.eq`'s declaration.
#[test]
fn a_map_of_functions_has_no_equality() {
    let src = r#"
namespace test.zy4
  import anthill.prelude.{Map, String, Int64, Bool}
  operation same(a: Map[K = String, V = (x: Int64) -> Int64], b: Map[K = String, V = (x: Int64) -> Int64]) -> Bool = a = b
end
"#;
    let errs = load_errors_of(src);
    assert!(errs.iter().any(|e| e.contains("PartialEq")), "{errs:?}");
}
