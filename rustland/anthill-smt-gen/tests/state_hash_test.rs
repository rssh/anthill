//! `state_hash` correctness tests (proposal 030 phase α.4).
//!
//! Pin: a change to ANY transitively-consulted rule body or referenced
//! fact MUST change the state hash. Mirrors `cache_key_test.rs` but
//! exercises only the kb-state-slice envelope — no SMT document, no
//! tactic, no solver-version. Two proofs over the same kb slice produce
//! the same state hash regardless of which tactic discharged them.

mod common;

use std::collections::BTreeSet;

use anthill_smt_gen::cache::{state_hash, visited_program};

fn hash_for(src: &str) -> String {
    let kb = common::load_kb_with(src);
    let visited: BTreeSet<String> = [
        "test.cache.proof_a",
        "test.cache.b",
        "test.cache.c",
        "test.cache.d",
        "test.cache.d_a",
        "test.cache.d_b",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();

    state_hash(&kb, &visited)
}

const BASE_SRC: &str = r#"
    namespace test.cache
      import anthill.prelude.PartialEq.{eq}
      rule proof_a(?r: anthill.prelude.Int64) :- b(?r), c(?r), d(?r)
      rule b(?r: anthill.prelude.Int64)       :- eq(?r, 1)
      rule c(?r: anthill.prelude.Int64)       :- eq(?r, 2)
      rule d(?r: anthill.prelude.Int64)       :- d_a(?r), d_b(?r)
      rule d_a(?r: anthill.prelude.Int64)     :- eq(?r, 10)
      rule d_b(?r: anthill.prelude.Int64)     :- eq(?r, 20)
    end
"#;

#[test]
fn stable_under_no_change() {
    assert_eq!(hash_for(BASE_SRC), hash_for(BASE_SRC));
}

#[test]
fn changes_on_direct_dep_body_change() {
    let modified = BASE_SRC.replace(
        "rule b(?r: anthill.prelude.Int64)       :- eq(?r, 1)",
        "rule b(?r: anthill.prelude.Int64)       :- eq(?r, 99)",
    );
    assert_ne!(BASE_SRC, modified);
    assert_ne!(hash_for(BASE_SRC), hash_for(&modified));
}

#[test]
fn changes_on_transitive_dep_body_change() {
    // Headline: d_b is two hops from proof_a (proof_a → d → d_b).
    let modified = BASE_SRC.replace(
        "rule d_b(?r: anthill.prelude.Int64)     :- eq(?r, 20)",
        "rule d_b(?r: anthill.prelude.Int64)     :- eq(?r, 21)",
    );
    assert_ne!(BASE_SRC, modified);
    assert_ne!(hash_for(BASE_SRC), hash_for(&modified));
}

#[test]
fn changes_on_referenced_fact_change() {
    let with_fact = format!(
        "{BASE_SRC}\n    namespace test.cache_facts\n      \
         entity Cfg(scale: Int64)\n      fact Cfg(scale: 5)\n    end\n"
    );
    let modified = with_fact.replace("fact Cfg(scale: 5)", "fact Cfg(scale: 6)");

    let with_ref = with_fact.replace(
        "rule proof_a(?r: anthill.prelude.Int64) :- b(?r), c(?r), d(?r)",
        "rule proof_a(?r: anthill.prelude.Int64) :- b(?r), c(?r), d(?r), test.cache_facts.Cfg(scale: ?_s)",
    );
    let mod_with_ref = modified.replace(
        "rule proof_a(?r: anthill.prelude.Int64) :- b(?r), c(?r), d(?r)",
        "rule proof_a(?r: anthill.prelude.Int64) :- b(?r), c(?r), d(?r), test.cache_facts.Cfg(scale: ?_s)",
    );

    let kb1 = common::load_kb_with(&with_ref);
    let kb2 = common::load_kb_with(&mod_with_ref);
    let visited: BTreeSet<String> = std::iter::once("test.cache.proof_a".to_string()).collect();
    assert_ne!(state_hash(&kb1, &visited), state_hash(&kb2, &visited));
}

#[test]
fn ignores_smt_document_and_tactic() {
    // Different SMT documents and tactics must NOT affect the state
    // hash — that's its whole point vs build_key. Two discharges of
    // the same proof under different solver invocations should yield
    // the same state hash so the registry can recognise "same kb
    // state, different tactic" without re-discharging.
    let kb = common::load_kb_with(BASE_SRC);
    let visited: BTreeSet<String> = std::iter::once("test.cache.proof_a".to_string()).collect();
    let h = state_hash(&kb, &visited);
    // The hash is purely a function of (kb, visited) — re-call yields
    // the same digest, and the helper has no other inputs to depend on.
    assert_eq!(h, state_hash(&kb, &visited));
}

/// A bodied operation, visited on its own — as the emitter records an operation
/// a proof called. No visited RULE here: a rule calling `f` would reference `eq`,
/// and `f`'s defining `eq` fact would then carry the body change into the hash by
/// itself, so the op-body test below would pass without the code it tests.
const OP_SRC: &str = r#"
    namespace test.cache.op
      operation f(x: Int64) -> Int64 = x + 1
    end
"#;

fn op_visited() -> BTreeSet<String> {
    std::iter::once("test.cache.op.f".to_string()).collect()
}

/// A visited operation's BODY is part of the slice: a proof that went through
/// `f` depends on what `f` computes. Fails without the `op_body_node` arm of
/// `walk_visited` — a loaded op has no clauses under its own functor, so the
/// two hashes were equal.
#[test]
fn changes_on_visited_operation_body_change() {
    let modified = OP_SRC.replace("= x + 1", "= x + 2");
    assert_ne!(OP_SRC, modified);
    let kb1 = common::load_kb_with(OP_SRC);
    let kb2 = common::load_kb_with(&modified);
    assert_ne!(
        state_hash(&kb1, &op_visited()),
        state_hash(&kb2, &op_visited())
    );
}

/// The hash covers the KB AS LOADED. `anthill prove` synthesizes a defining
/// rule under a bodied operation's own functor when a proof calls it
/// (WI-669/687), so a later record of the same run saw a clause under `f` that
/// the freshly loaded KB `anthill check` hashes does not have — every such
/// record read as stale (measured: 9 of lf1's 14 proofs). Fails without the
/// `is_loaded_rule` filter in `walk_visited`.
#[test]
fn ignores_a_defining_rule_synthesized_after_load() {
    let mut kb = common::load_kb_with(OP_SRC);
    let before = state_hash(&kb, &op_visited());

    let f = kb.try_resolve_symbol("test.cache.op.f").expect("f resolves");
    let rid = kb
        .synthesize_op_defining_rule(f)
        .expect("f's body yields a defining rule");
    assert!(
        kb.rules_by_functor(f).contains(&rid),
        "the synthesized rule sits under `f`, where the walk looks"
    );

    assert_eq!(before, state_hash(&kb, &op_visited()));
}

/// A LABELED rule's clause sits under its head's functor (`gte`), not under its
/// label — a cited `-:` lemma is the common case. Found the way `using` finds
/// it, label first. Fails when the walk looks up by functor only: the label
/// owns no clauses there, so the edit went unseen.
#[test]
fn changes_on_labeled_rule_body_change() {
    let src = r#"
        namespace test.cache.labeled
          import anthill.prelude.PartialOrd.{gte}
          rule lemma: gte(?x, 3.0) :- gte(?x, 5.0)
        end
    "#;
    let modified = src.replace("gte(?x, 5.0)", "gte(?x, 6.0)");
    assert_ne!(src, modified);
    let visited: BTreeSet<String> =
        std::iter::once("test.cache.labeled.lemma".to_string()).collect();
    assert_ne!(
        state_hash(&common::load_kb_with(src), &visited),
        state_hash(&common::load_kb_with(&modified), &visited)
    );
}

/// A PROOF BY DERIVATION RESTS ON THE PROGRAM (`visited_program`): every edit of a loaded source
/// moves its hash, one of what no rule reaches too, and the same text gives the same hash in
/// another KB. Fails with the entry hashed as a name that resolves to nothing.
#[test]
fn a_derivation_rests_on_the_text_of_the_program() {
    let src = r#"
        namespace test.cache.program
          import anthill.prelude.{Int64}
          entity Light(level: Int64)
          fact Light(level: 3)
          operation helper(n: Int64) -> Int64 = n + 1
          operation unused(n: Int64) -> Int64 = n + 7
          rule shines(?b: Int64) :- Light(level: ?b), ?b <=> helper(2)
        end
    "#;
    let program = BTreeSet::from([visited_program()]);
    let hash = |text: &str| state_hash(&common::load_kb_with(text), &program);
    let before = hash(src);
    assert_eq!(before, hash(src));
    for (from, to) in [
        ("n + 1", "n + 100"),
        ("n + 7", "n + 8"),
        ("level: 3", "level: 4"),
    ] {
        let edited = src.replace(from, to);
        assert_ne!(src, edited);
        assert_ne!(before, hash(&edited), "`{from}` -> `{to}`");
    }
}

/// What a z3 proof read of an operation it visited: its parameters and the fields of an entity it
/// constructs or matches, in their declared order, by which a positional call, construction or
/// pattern gives them, and their types; the labels its body writes; its patterns. Each row edits
/// (`@`) one, and an edit of an operation no proof visited moves nothing.
///
/// The fields were found by /code-review 2026-12-29: a z3 proof of `Pt(1, 200).a` read as current
/// after the fields of `Pt` changed places, which had been caught through the stored equations.
///
/// BACKED OUT, each fails its rows: what a name declares not hashed, the first five; a pattern's
/// constructor not referenced, the two that match an entity; a pattern hashed as nothing, those two
/// and `a pattern`; a child without its label, `a label`.
#[test]
fn changes_on_a_visited_operations_parameters_labels_and_patterns() {
    let visited = BTreeSet::from(["test.cache.sig.helper".to_string()]);
    let hash = |declarations: &str, text: &str| {
        let kb = common::load_kb_with(&format!(
            "namespace test.cache.sig\n import anthill.prelude.{{BigInt, Float, Int64}}\n \
             entity pair(a: Int64, b: Int64)\n {}\n end\n",
            declarations.replace('@', text)
        ));
        state_hash(&kb, &visited)
    };
    let rows = [
        (
            "the parameters' order",
            "operation helper(@) -> Int64 = a - b",
            ("a: Int64, b: Int64", "b: Int64, a: Int64"),
        ),
        (
            "the fields' order",
            "entity Pt(@)\n operation helper(n: Int64) -> Int64 = Pt(1, 200).a",
            ("a: Int64, b: Int64", "b: Int64, a: Int64"),
        ),
        (
            "a field's type",
            "entity Pt(a: Int64, b: @)\n \
             operation helper(p: Pt) -> Int64 = match p\n case Pt(x, y) -> x",
            ("Int64", "BigInt"),
        ),
        (
            "the fields' order, in a pattern",
            "enum Shape\n entity box(@)\n entity dot\n end\n import test.cache.sig.Shape.{box, dot}\n \
             operation helper(s: Shape) -> Int64 = match s\n case box(x, y) -> x\n case dot -> 0",
            ("a: Int64, b: Int64", "b: Int64, a: Int64"),
        ),
        (
            "a parameter's type",
            "operation helper(a: @) -> Int64 = 1",
            ("Int64", "Float"),
        ),
        (
            "a label",
            "operation helper(n: Int64) -> Int64 = pair(@).a",
            ("a: 3, b: 5", "b: 3, a: 5"),
        ),
        (
            "a pattern",
            "operation helper(n: Int64) -> Int64 = match n\n case @ -> 3\n case _ -> 100",
            ("2", "7"),
        ),
    ];
    let missed: Vec<&str> = rows
        .iter()
        .filter(|(_, declarations, (from, to))| hash(declarations, from) == hash(declarations, to))
        .map(|(what, ..)| *what)
        .collect();
    assert_eq!(missed, Vec::<&str>::new(), "an edit the hash does not see");

    let beside = "operation helper(n: Int64) -> Int64 = n + 1\n \
                  operation unused(n: Int64) -> Int64 = n + @";
    assert_eq!(hash(beside, "1"), hash(beside, "100"));
}
