//! A call written in a FACT keeps its bracket (`Map.empty[K = String, V = Int64]()`, WI-20261129-
//! ZY2BQ), stored as each entry's type TERM — whichever carrier the loader built the entry on.
//! A type alias written there rides an occurrence (`TypeNode::Aliased`) and is stored as the type
//! it stands for; a type that holds a value (`Foo[T = Int64, N = 3]`) rides one of its own and is
//! stored as its term. The loader's `fact_call_bracket` asked every entry to be a `Value::Term`
//! instead, and refused either "binds a type a stored term cannot hold" — and, under
//! `ANTHILL_TEST_NODE_CARRIER=1`, which puts every type a call's bracket names on an occurrence,
//! every bracketed call in a fact: 29 rows of wi_scpw9, wi_zy2bq and wi839 (MEASURED 2026-12-25).
//!
//! Back-out (MEASURED 2026-12-25, `load.rs` restored by hash): `load.rs` as at a8c2f9b70, the four
//! rows that write an alias or a value-holding type in a fact's bracket fail, the fact refused at
//! load. THE CONTROL, a bracket written without an alias, passes either way.
use anthill_core::eval::Value;
use anthill_core::kb::KnowledgeBase;
use anthill_core::persistence::print::TermPrinter;

use crate::common::{interp_for, load_errors_of, query_unary};

const SRC: &str = r#"
namespace test.fbocc
  import anthill.prelude.{Map, String, Int64}

  sort Key = String
  sort Foo
    sort T = ?
    sort N = ?
    entity foo(v: T)
  end

  entity HoldsM(tag: String, m: Map[K = String, V = Int64])
  fact HoldsM(tag: "alias", m: Map.put(Map.put(Map.empty[K = Key, V = Int64](), "a", 1), "b", 2))
  fact HoldsM(tag: "plain", m: Map.put(Map.put(Map.empty[K = String, V = Int64](), "a", 1), "b", 2))
  entity HoldsF(m: Map[K = String, V = Foo[T = Int64, N = 3]])
  fact HoldsF(m: Map.put(Map.empty[K = String, V = Foo[T = Int64, N = 3]](), "a", foo(v: 1)))

  rule sizeAlias(?n) :- HoldsM(tag: "alias", m: ?m), Map.size(?m) <=> ?n
  rule sizePlain(?n) :- HoldsM(tag: "plain", m: ?m), Map.size(?m) <=> ?n
  rule sizeFoo(?n) :- HoldsF(m: ?m), Map.size(?m) <=> ?n
end
"#;

/// The one definite answer of `test.fbocc.<rel>(?r)`, as an integer.
fn one_int(kb: &mut KnowledgeBase, rel: &str) -> i64 {
    match query_unary(kb, &format!("test.fbocc.{rel}")).as_slice() {
        [(Value::Int(n), true)] => *n,
        other => panic!("`{rel}`: one definite integer, got {other:?}"),
    }
}

/// The map field `m` of each fact of `test.fbocc.<entity>`, as its stored term, printed.
fn stored_maps(kb: &mut KnowledgeBase, entity: &str) -> Vec<String> {
    let sym = kb
        .try_resolve_symbol(&format!("test.fbocc.{entity}"))
        .expect("the entity");
    let mut out = Vec::new();
    for rid in kb.rules_by_functor(sym).to_vec() {
        let head = kb.rule_head(rid);
        let m = anthill_core::kb::term_view::TermView::named_field(&head, kb, "m")
            .and_then(|v| v.as_term_id())
            .expect("the fact's map, a stored term");
        out.push(TermPrinter::new(kb).print_value(&Value::term(m)));
    }
    out
}

/// A map a fact makes through a type alias is a running map wherever an operation meets it:
/// `Map.size` in a rule body counts its entries.
///
/// FAILS WHEN BACKED OUT: the fixture is refused at load.
#[test]
fn a_facts_map_made_through_an_alias_runs() {
    let mut interp = interp_for(SRC);
    assert_eq!(one_int(interp.kb_mut(), "sizeAlias"), 2);
}

/// The alias is stored as the type it stands for, so the fact written through it and the one
/// written without it hold ONE term, and that term names `String`.
///
/// FAILS WHEN BACKED OUT: the fixture is refused at load.
#[test]
fn a_fact_written_through_an_alias_stores_the_type_it_stands_for() {
    let mut interp = interp_for(SRC);
    let maps = stored_maps(interp.kb_mut(), "HoldsM");
    assert_eq!(maps.len(), 2, "{maps:?}");
    assert_eq!(
        maps[0], maps[1],
        "one term through the alias and without it"
    );
    assert_eq!(
        maps[0],
        r#"put(put(empty[K = String, V = Int64](), "a", 1), "b", 2)"#
    );
}

/// A type that holds a value, written in a fact's bracket, is stored as its term, and the map
/// runs.
///
/// FAILS WHEN BACKED OUT: the fixture is refused at load.
#[test]
fn a_type_holding_a_value_in_a_facts_bracket_is_stored() {
    let mut interp = interp_for(SRC);
    let kb = interp.kb_mut();
    assert_eq!(one_int(kb, "sizeFoo"), 1);
    assert_eq!(
        stored_maps(kb, "HoldsF"),
        vec![r#"put(empty[K = String, V = Foo[T = Int64, N = 3]](), "a", foo(v: 1))"#.to_string()]
    );
}

/// The bracket written through an alias is held to the call as any bracket is: an alias for a
/// key type the field does not have is the fact typer's mismatch, naming the type the alias
/// stands for.
///
/// FAILS WHEN BACKED OUT: the refusal is the loader's "a stored term cannot hold" instead.
#[test]
fn an_alias_bracket_is_held_to_the_field_as_any_bracket_is() {
    let errs = load_errors_of(
        r#"
namespace test.fbocc2
  import anthill.prelude.{Map, String, Int64}
  sort Num = Int64
  entity HoldsM(m: Map[K = String, V = Int64])
  fact HoldsM(m: Map.empty[K = Num, V = Int64]())
end
"#,
    );
    assert_eq!(errs.len(), 1, "{errs:#?}");
    assert!(
        errs[0].contains("type mismatch") && errs[0].contains("Map[K = Int64, V = Int64]"),
        "the typer's mismatch at the stood-for type: {errs:#?}"
    );
}

/// THE CONTROL: a bracket that names its types with no alias and no value is stored and runs as
/// it did. Passes either way.
#[test]
fn a_bracket_written_without_an_alias_runs() {
    let mut interp = interp_for(
        r#"
namespace test.fbocc
  import anthill.prelude.{Map, String, Int64}
  entity HoldsM(tag: String, m: Map[K = String, V = Int64])
  fact HoldsM(tag: "plain", m: Map.put(Map.put(Map.empty[K = String, V = Int64](), "a", 1), "b", 2))
  rule sizePlain(?n) :- HoldsM(tag: "plain", m: ?m), Map.size(?m) <=> ?n
end
"#,
    );
    let kb = interp.kb_mut();
    assert_eq!(one_int(kb, "sizePlain"), 2);
    assert_eq!(
        stored_maps(kb, "HoldsM"),
        vec![r#"put(put(empty[K = String, V = Int64](), "a", 1), "b", 2)"#.to_string()]
    );
}
