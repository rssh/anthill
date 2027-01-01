//! Resolver primitives: push_choice and the derived `or` rule.
//!
//! WI-909 — EVERY FIXTURE HERE IMPORTS `push_choice`. It left `load::PRELUDE_QUALIFIED`
//! with the reflection result sorts: a corpus census found no `.anthill` file writing it
//! bare, so the rung was carrying only CLI query patterns and Rust fixtures like these.
//! The stdlib's own `rule or(?a, ?b) :- push_choice(?a, ?b)` never needed it — that rule
//! is written INSIDE `anthill.kernel`, where scope resolution answers, which is why the
//! stdlib kept loading while these four rows went red.
//!
//! Proposal 033 / WI-075. Verifies that `anthill.kernel.push_choice(?a, ?b)`
//! creates a binary choice point with shared frame tail, and that the
//! `or(?a, ?b) :- push_choice(?a, ?b)` rule lifts the primitive to a
//! regular rule head.

use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::term::{Term, TermId};
use anthill_core::kb::KnowledgeBase;
use smallvec::SmallVec;

/// Build a `Term::Ref(qualified_name_sym)` term — matches how entities
/// stored in args appear in the KB after loading.
fn ref_term(kb: &mut KnowledgeBase, qualified: &str) -> TermId {
    let sym = kb
        .try_resolve_symbol(qualified)
        .unwrap_or_else(|| panic!("symbol {qualified} not in KB"));
    kb.alloc(Term::Ref(sym))
}

/// WI-880 — THE FULL CLOSURE, `stdlib/` alone until then. The host bindings carry the
/// `operation_map` clauses, so without them the reflection accessors are unimplemented
/// and `contains`'s eval bridge — which reads `a.k` through `field_access` — dies
/// `OperationBodyMissing`. Invisible while those were registered by hardcoded name.
use crate::common::load_kb_with as load_with;

#[test]
fn push_choice_yields_two_solutions_via_facts() {
    // Both branches dispatch to user-defined predicates whose facts unify
    // with the goal. Each branch yields one solution.
    let src = r#"
        namespace test.pc.both
          import anthill.kernel.{push_choice}
          sort Branch
            entity b1
            entity b2
          end
          fact left_branch(b1)
          fact right_branch(b2)
          rule chooses(?x)
            :- push_choice(left_branch(?x), right_branch(?x))
        end
    "#;
    let mut kb = load_with(src);
    let chooses_sym = kb.try_resolve_symbol("test.pc.both.chooses").unwrap();
    let x_sym = kb.intern("_x");
    let x_vid = kb.fresh_var(x_sym);
    let x_term = kb.alloc(Term::Var(anthill_core::kb::term::Var::Global(x_vid)));
    let goal = kb.alloc(Term::Fn {
        functor: chooses_sym,
        pos_args: SmallVec::from_slice(&[x_term]),
        named_args: SmallVec::new(),
    });
    let cfg = ResolveConfig::default();
    let solutions = kb.resolve(&[goal], &cfg).expect("the query types");
    assert_eq!(
        solutions.len(),
        2,
        "two branches × one fact each = 2 solutions"
    );

    // Distinct bindings for ?x: one solution has ?x = b1, other has ?x = b2.
    let b1 = ref_term(&mut kb, "test.pc.both.Branch.b1");
    let b2 = ref_term(&mut kb, "test.pc.both.Branch.b2");
    let mut bindings: Vec<u32> = solutions
        .iter()
        .map(|sol| kb.reify(x_term, &sol.subst).expect_term().raw())
        .collect();
    bindings.sort();
    let mut expected = vec![b1.raw(), b2.raw()];
    expected.sort();
    assert_eq!(bindings, expected, "branches must bind ?x to b1 and b2");
}

#[test]
fn push_choice_yields_one_solution_when_only_one_branch_matches() {
    // First branch's predicate has no facts; second branch's predicate
    // has one fact. Resolver yields exactly one solution from the
    // second branch.
    let src = r#"
        namespace test.pc.one
          import anthill.kernel.{push_choice}
          sort Branch
            entity b1
            entity b2
          end
          fact right_branch(b1)
          rule chooses(?x)
            :- push_choice(missing_branch(?x), right_branch(?x))
        end
    "#;
    let mut kb = load_with(src);
    let chooses_sym = kb.try_resolve_symbol("test.pc.one.chooses").unwrap();
    let x_sym = kb.intern("_x");
    let x_vid = kb.fresh_var(x_sym);
    let x_term = kb.alloc(Term::Var(anthill_core::kb::term::Var::Global(x_vid)));
    let goal = kb.alloc(Term::Fn {
        functor: chooses_sym,
        pos_args: SmallVec::from_slice(&[x_term]),
        named_args: SmallVec::new(),
    });
    let cfg = ResolveConfig::default();
    let solutions = kb.resolve(&[goal], &cfg).expect("the query types");
    assert_eq!(solutions.len(), 1, "only the second branch should succeed");
    let b1 = ref_term(&mut kb, "test.pc.one.Branch.b1");
    assert_eq!(kb.reify(x_term, &solutions[0].subst).expect_term(), b1);
}

#[test]
fn push_choice_yields_zero_solutions_when_both_branches_fail() {
    // Both branches' predicates have no matching facts.
    let src = r#"
        namespace test.pc.none
          import anthill.kernel.{push_choice}
          sort Branch
            entity b1
          end
          rule chooses(?x)
            :- push_choice(missing_a(?x), missing_b(?x))
        end
    "#;
    let mut kb = load_with(src);
    let chooses_sym = kb.try_resolve_symbol("test.pc.none.chooses").unwrap();
    let x_sym = kb.intern("_x");
    let x_vid = kb.fresh_var(x_sym);
    let x_term = kb.alloc(Term::Var(anthill_core::kb::term::Var::Global(x_vid)));
    let goal = kb.alloc(Term::Fn {
        functor: chooses_sym,
        pos_args: SmallVec::from_slice(&[x_term]),
        named_args: SmallVec::new(),
    });
    let cfg = ResolveConfig::default();
    let solutions = kb.resolve(&[goal], &cfg).expect("the query types");
    assert_eq!(solutions.len(), 0, "both branches fail — no solutions");
}

#[test]
fn or_rule_succeeds_via_either_branch_with_facts() {
    // The derived `or` rule lifts push_choice to a regular head functor.
    let src = r#"
        namespace test.pc.or_rule
          import anthill.kernel.{push_choice}
          import anthill.kernel.{or}
          sort Tag
            entity t1
            entity t2
          end
          fact left_tag(t1)
          fact right_tag(t2)
          rule tagged(?x)
            :- or(left_tag(?x), right_tag(?x))
        end
    "#;
    let mut kb = load_with(src);
    let tagged_sym = kb.try_resolve_symbol("test.pc.or_rule.tagged").unwrap();
    let x_sym = kb.intern("_x");
    let x_vid = kb.fresh_var(x_sym);
    let x_term = kb.alloc(Term::Var(anthill_core::kb::term::Var::Global(x_vid)));
    let goal = kb.alloc(Term::Fn {
        functor: tagged_sym,
        pos_args: SmallVec::from_slice(&[x_term]),
        named_args: SmallVec::new(),
    });
    let cfg = ResolveConfig::default();
    let solutions = kb.resolve(&[goal], &cfg).expect("the query types");
    assert_eq!(
        solutions.len(),
        2,
        "or should yield one solution per succeeding branch"
    );

    let t1 = ref_term(&mut kb, "test.pc.or_rule.Tag.t1");
    let t2 = ref_term(&mut kb, "test.pc.or_rule.Tag.t2");
    let mut bindings: Vec<u32> = solutions
        .iter()
        .map(|sol| kb.reify(x_term, &sol.subst).expect_term().raw())
        .collect();
    bindings.sort();
    let mut expected = vec![t1.raw(), t2.raw()];
    expected.sort();
    assert_eq!(bindings, expected, "or branches must bind ?x to t1 and t2");
}

#[test]
fn push_choice_shares_tail_with_both_branches() {
    // push_choice(a, b), c — both branches must run c.
    // c is a fact-based goal that binds ?y. Verifies the shared-tail
    // contract: both Continuation candidates inherit frame.goals[1..].
    let src = r#"
        namespace test.pc.tail
          import anthill.kernel.{push_choice}
          sort Tag
            entity t1
            entity t2
          end
          sort Marker
            entity m1
          end
          fact left_tag(t1)
          fact right_tag(t2)
          fact has_marker(m1)
          rule tagged(?x, ?y)
            :- push_choice(left_tag(?x), right_tag(?x)), has_marker(?y)
        end
    "#;
    let mut kb = load_with(src);
    let tagged_sym = kb.try_resolve_symbol("test.pc.tail.tagged").unwrap();
    let x_sym = kb.intern("_x");
    let y_sym = kb.intern("_y");
    let x_vid = kb.fresh_var(x_sym);
    let y_vid = kb.fresh_var(y_sym);
    let x_term = kb.alloc(Term::Var(anthill_core::kb::term::Var::Global(x_vid)));
    let y_term = kb.alloc(Term::Var(anthill_core::kb::term::Var::Global(y_vid)));
    let goal = kb.alloc(Term::Fn {
        functor: tagged_sym,
        pos_args: SmallVec::from_slice(&[x_term, y_term]),
        named_args: SmallVec::new(),
    });
    let cfg = ResolveConfig::default();
    let solutions = kb.resolve(&[goal], &cfg).expect("the query types");
    assert_eq!(
        solutions.len(),
        2,
        "two branches × shared tail = 2 solutions"
    );

    let m1 = ref_term(&mut kb, "test.pc.tail.Marker.m1");
    for sol in &solutions {
        let y_reified = kb.reify(y_term, &sol.subst).expect_term();
        assert_eq!(y_reified, m1, "tail goal must run on each branch");
    }

    let t1 = ref_term(&mut kb, "test.pc.tail.Tag.t1");
    let t2 = ref_term(&mut kb, "test.pc.tail.Tag.t2");
    let mut x_bindings: Vec<u32> = solutions
        .iter()
        .map(|sol| kb.reify(x_term, &sol.subst).expect_term().raw())
        .collect();
    x_bindings.sort();
    let mut expected = vec![t1.raw(), t2.raw()];
    expected.sort();
    assert_eq!(x_bindings, expected, "two branches yield distinct ?x");
}

#[test]
fn or_rule_handles_nested_disjunction() {
    // or(or(p, q), r) — three branches, shared variable binds to three
    // distinct values. Validates that the Continuation candidates from an
    // outer push_choice can themselves trigger an inner push_choice (via
    // the `or` rule unfolding) and that all three leaf solutions surface.
    let src = r#"
        namespace test.pc.nested
          import anthill.kernel.{push_choice}
          import anthill.kernel.{or}
          sort Tag
            entity ta
            entity tb
            entity tc
          end
          fact branch_a(ta)
          fact branch_b(tb)
          fact branch_c(tc)
          rule chooses(?x)
            :- or(or(branch_a(?x), branch_b(?x)), branch_c(?x))
        end
    "#;
    let mut kb = load_with(src);
    let chooses_sym = kb.try_resolve_symbol("test.pc.nested.chooses").unwrap();
    let x_sym = kb.intern("_x");
    let x_vid = kb.fresh_var(x_sym);
    let x_term = kb.alloc(Term::Var(anthill_core::kb::term::Var::Global(x_vid)));
    let goal = kb.alloc(Term::Fn {
        functor: chooses_sym,
        pos_args: SmallVec::from_slice(&[x_term]),
        named_args: SmallVec::new(),
    });
    let cfg = ResolveConfig::default();
    let solutions = kb.resolve(&[goal], &cfg).expect("the query types");
    assert_eq!(
        solutions.len(),
        3,
        "nested or yields one solution per leaf branch"
    );

    let ta = ref_term(&mut kb, "test.pc.nested.Tag.ta");
    let tb = ref_term(&mut kb, "test.pc.nested.Tag.tb");
    let tc = ref_term(&mut kb, "test.pc.nested.Tag.tc");
    let mut bindings: Vec<u32> = solutions
        .iter()
        .map(|sol| kb.reify(x_term, &sol.subst).expect_term().raw())
        .collect();
    bindings.sort();
    let mut expected = vec![ta.raw(), tb.raw(), tc.raw()];
    expected.sort();
    assert_eq!(bindings, expected, "all three branches must contribute");
}

#[test]
fn or_rule_isolates_substitutions_across_branches() {
    // Branches that bind a shared ?x to different values must not leak
    // bindings across each other. After branch A binds ?x = ta, branch B
    // must start from σ where ?x is unbound and bind it to tb (not stay
    // pinned to ta).
    let src = r#"
        namespace test.pc.isolate
          import anthill.kernel.{push_choice}
          import anthill.kernel.{or}
          sort Tag
            entity ta
            entity tb
          end
          fact branch_a(ta)
          fact branch_b(tb)
          rule chooses(?x)
            :- or(branch_a(?x), branch_b(?x))
        end
    "#;
    let mut kb = load_with(src);
    let chooses_sym = kb.try_resolve_symbol("test.pc.isolate.chooses").unwrap();
    let x_sym = kb.intern("_x");
    let x_vid = kb.fresh_var(x_sym);
    let x_term = kb.alloc(Term::Var(anthill_core::kb::term::Var::Global(x_vid)));
    let goal = kb.alloc(Term::Fn {
        functor: chooses_sym,
        pos_args: SmallVec::from_slice(&[x_term]),
        named_args: SmallVec::new(),
    });
    let cfg = ResolveConfig::default();
    let solutions = kb.resolve(&[goal], &cfg).expect("the query types");
    assert_eq!(solutions.len(), 2);

    let ta = ref_term(&mut kb, "test.pc.isolate.Tag.ta");
    let tb = ref_term(&mut kb, "test.pc.isolate.Tag.tb");
    let bindings: std::collections::HashSet<u32> = solutions
        .iter()
        .map(|sol| kb.reify(x_term, &sol.subst).expect_term().raw())
        .collect();
    let expected: std::collections::HashSet<u32> = [ta.raw(), tb.raw()].into_iter().collect();
    assert_eq!(
        bindings, expected,
        "σ isolation: each branch must bind ?x to its own value, not leak across"
    );
}

#[test]
fn wi580_relational_append_solves_first_arg() {
    // WI-580 §3.3: abstract-interpretation-on-suspend. Solve `append(?a, [3]) ===
    // [1,3]` for the unground first arg — the <=> rules can't (they need a
    // ground-headed first arg); the body-unfold case-split does, converging to
    // the unique ?a = [1]. `===`: the split decides by structure, and a `=` at `List` is its
    // member's, which starts none (WI-20261105-CBRD2).
    let src = r#"
        namespace test.wi580ra
          import anthill.prelude.List.{append, cons, nil}
          rule solve(?a: anthill.prelude.List[anthill.prelude.Int64]) :- append(?a, cons(head: 3, tail: nil)) === cons(head: 1, tail: cons(head: 3, tail: nil))
        end
    "#;
    let mut kb = load_with(src);
    let solve_sym = kb.try_resolve_symbol("test.wi580ra.solve").unwrap();
    let s = kb.intern("_a");
    let a_vid = kb.fresh_var(s);
    let a_term = kb.alloc(Term::Var(anthill_core::kb::term::Var::Global(a_vid)));
    let goal = kb.alloc(Term::Fn {
        functor: solve_sym,
        pos_args: SmallVec::from_slice(&[a_term]),
        named_args: SmallVec::new(),
    });
    let sols = kb.resolve(&[goal], &ResolveConfig::default()).expect("the query types");
    let definite: Vec<_> = sols.iter().filter(|s| s.is_definite()).collect();
    assert_eq!(
        definite.len(),
        1,
        "expected exactly one definite solution; got {} total",
        sols.len()
    );

    // ?a must be [1] = cons(head:1, tail:nil). Compare hash-consed TermIds.
    let one = kb.alloc(Term::Const(anthill_core::kb::term::Literal::Int(1)));
    let conss = kb.try_resolve_symbol("anthill.prelude.List.cons").unwrap();
    let fields = kb.entity_field_names(conss).expect("cons fields").to_vec();
    let (heads, tails) = (fields[0], fields[1]);
    let nilt = {
        let nils = kb.try_resolve_symbol("anthill.prelude.List.nil").unwrap();
        kb.alloc(Term::Ref(nils))
    };
    let mut na =
        SmallVec::<[(anthill_core::intern::Symbol, anthill_core::kb::term::TermId); 2]>::new();
    na.push((heads, one));
    na.push((tails, nilt));
    na.sort_by_key(|(s, _)| s.index());
    let expected = kb.alloc(Term::Fn {
        functor: conss,
        pos_args: SmallVec::new(),
        named_args: na,
    });

    // WI-690 inc2: the unfold binds ?a to a Node pattern, so the answer now rides
    // the Node carrier; lower it (any carrier) to its Term twin and compare.
    let got_val = kb.reify(a_term, &definite[0].subst);
    let got = anthill_core::kb::node_occurrence::value_to_term(&mut kb, &got_val)
        .expect("?a should reify to a ground term (any carrier)");
    assert_eq!(got, expected, "?a should be [1] (cons(1,nil))");
}

#[test]
fn wi668_term_carried_opcall_eq_case_splits() {
    // WI-668 regression guard. A DIRECT term-level SemEq query (not wrapped in a
    // rule) carries its op-call operand as `Value::Term` — `walk_view` yields a
    // `Value::term` for any `Term::Fn`, and `resolve(&[term])` enters goals as
    // `Value::Term`. The WI-580 unfold must still recognize such an operand and
    // case-split; `op_call_as_occ` keeps a `Value::Term` arm precisely for this
    // carrier (rule-body atoms arrive as `Value::Node` and hit the other arm, so
    // `wi580_relational_append_solves_first_arg`, which wraps the eq in a rule,
    // does NOT exercise this path). Same equation, queried as a bare `struct_eq(...)`.
    let src = r#"
        namespace test.wi668
          import anthill.prelude.{Int64, List}
          import anthill.prelude.List.{append, cons, nil}
          rule ints(?l: List[Int64]) :- true
        end
    "#;
    let mut kb = load_with(src);

    let conss = kb.try_resolve_symbol("anthill.prelude.List.cons").unwrap();
    let nils = kb.try_resolve_symbol("anthill.prelude.List.nil").unwrap();
    let appends = kb
        .try_resolve_symbol("anthill.prelude.List.append")
        .unwrap();
    let fields = kb.entity_field_names(conss).expect("cons fields").to_vec();
    let (heads, tails) = (fields[0], fields[1]);

    let mk_cons = |kb: &mut KnowledgeBase, h: TermId, t: TermId| -> TermId {
        let mut na = SmallVec::<[(anthill_core::intern::Symbol, TermId); 2]>::new();
        na.push((heads, h));
        na.push((tails, t));
        na.sort_by_key(|(s, _)| s.index());
        kb.alloc(Term::Fn {
            functor: conss,
            pos_args: SmallVec::new(),
            named_args: na,
        })
    };

    let nilt = kb.alloc(Term::Ref(nils));
    let three = kb.alloc(Term::Const(anthill_core::kb::term::Literal::Int(3)));
    let one = kb.alloc(Term::Const(anthill_core::kb::term::Literal::Int(1)));
    let three_nil = mk_cons(&mut kb, three, nilt); // [3]
    let one_three = mk_cons(&mut kb, one, three_nil); // [1,3]

    let s = kb.intern("_a");
    let a_vid = kb.fresh_var(s);
    let a_term = kb.alloc(Term::Var(anthill_core::kb::term::Var::Global(a_vid)));
    let append_call = kb.alloc(Term::Fn {
        functor: appends,
        pos_args: SmallVec::from_slice(&[a_term, three_nil]),
        named_args: SmallVec::new(),
    });
    let eq_sym = kb
        .try_resolve_symbol("anthill.kernel.struct_eq")
        .expect("struct_eq");
    let goal = kb.alloc(Term::Fn {
        functor: eq_sym,
        pos_args: SmallVec::from_slice(&[append_call, one_three]),
        named_args: SmallVec::new(),
    });

    // `?a` is typed by a goal before the call, which takes values alone (proposal 060 §3).
    let ints = kb.try_resolve_symbol("test.wi668.ints").unwrap();
    let typed = kb.alloc(Term::Fn {
        functor: ints,
        pos_args: SmallVec::from_slice(&[a_term]),
        named_args: SmallVec::new(),
    });
    let sols = kb.resolve(&[typed, goal], &ResolveConfig::default()).expect("the query types");
    let definite: Vec<_> = sols.iter().filter(|s| s.is_definite()).collect();
    assert_eq!(
        definite.len(),
        1,
        "direct term-level eq(append(?a,[3]),[1,3]) should solve ?a; got {} total",
        sols.len()
    );

    let expected = mk_cons(&mut kb, one, nilt); // [1]
                                                // WI-690 inc2: the Value::Term operand still case-splits (op_call_as_occ's
                                                // Term arm), but the answer now rides the Node carrier (Node unify goals);
                                                // lower it (any carrier) to its Term twin and compare.
    let got_val = kb.reify(a_term, &definite[0].subst);
    let got = anthill_core::kb::node_occurrence::value_to_term(&mut kb, &got_val)
        .expect("?a should reify to a ground term (any carrier)");
    assert_eq!(
        got, expected,
        "?a should be [1] (Value::Term operand case-splits; answer Node-carried)"
    );
}

#[test]
fn wi580_catchall_arm_declines_no_overgeneration() {
    // WI-580 §3.3 soundness: a body with a catch-all (`_`) arm is NOT disjoint —
    // case-splitting it would need "earlier arms didn't match" negation guards
    // (undecidable on an unground scrutinee). `folded_call_match` declines, so a
    // relational `eq(label(?n), "nonzero")` DELAYS (residual) instead of wrongly
    // enumerating a definite ?n (which would assert label(?n)="nonzero" for ALL
    // ?n, including ?n=0 where label(0)="zero").
    let src = r#"
        namespace test.wi580ca
          import anthill.prelude.{Int64, String}
          import anthill.prelude.PartialEq.{eq}
          import anthill.prelude.Option.{some}
          operation label(n: Int64) -> String =
            match n
              case 0 -> "zero"
              case _ -> "nonzero"
          rule q(?n: Int64) :- eq(label(?n), "nonzero")
        end
    "#;
    let mut kb = load_with(src);
    let q = kb.try_resolve_symbol("test.wi580ca.q").unwrap();
    let s = kb.intern("_n");
    let nvid = kb.fresh_var(s);
    let nt = kb.alloc(Term::Var(anthill_core::kb::term::Var::Global(nvid)));
    let goal = kb.alloc(Term::Fn {
        functor: q,
        pos_args: SmallVec::from_slice(&[nt]),
        named_args: SmallVec::new(),
    });
    let sols = kb.resolve(&[goal], &ResolveConfig::default()).expect("the query types");
    assert!(
        sols.iter().all(|s| !s.is_definite()),
        "a catch-all body must not over-generate a definite answer; got {} solution(s), some definite",
        sols.len(),
    );
}

#[test]
fn wi580_op_call_other_operand_that_waits_declines() {
    // WI-580 §3.3: the OTHER operand is read as its value (068 §1.1), and `append(upTo(?n), [4])`
    // waits on `?n`, so `unfold_eq_operand` declines and the goal DELAYS: each list that `?a` gets
    // (WI-20261221-KRBX3 stage S4) is an answer conditional on it.
    // Split against the waiting call, no arm could bind the hoisted variables against data:
    // read raw, the unfold recursed to the depth cap, 24 rows (WI-20261013-2HX69).
    let src = r#"
        namespace test.wi580oc
          import anthill.prelude.List.{append, cons, nil}
          import anthill.prelude.PartialEq.{eq}
          import anthill.prelude.Option.{some}
          import anthill.prelude.{Int64, List}
          operation upTo(n: Int64) -> List[Int64] =
            match n
              case 1 -> cons(head: 1, tail: nil)
              case _ -> nil
          rule q(?a: List[Int64], ?n: Int64) :- append(?a, cons(head: 3, tail: nil)) === append(upTo(?n), cons(head: 4, tail: nil))
        end
    "#;
    let mut kb = load_with(src);
    let q = kb.try_resolve_symbol("test.wi580oc.q").unwrap();
    let sa = kb.intern("_a");
    let sb = kb.intern("_b");
    let av = kb.fresh_var(sa);
    let bv = kb.fresh_var(sb);
    let at = kb.alloc(Term::Var(anthill_core::kb::term::Var::Global(av)));
    let bt = kb.alloc(Term::Var(anthill_core::kb::term::Var::Global(bv)));
    let goal = kb.alloc(Term::Fn {
        functor: q,
        pos_args: SmallVec::from_slice(&[at, bt]),
        named_args: SmallVec::new(),
    });
    let sols = kb.resolve(&[goal], &ResolveConfig::default()).expect("the query types");
    assert!(
        !sols.is_empty() && sols.iter().all(|s| !s.is_definite()),
        "an OTHER operand that waits declines the unfold: no decided answer; got {} solution(s)",
        sols.len(),
    );
}

// WI-580 member soundness: a custom `Eq` that compares field `k` and IGNORES
// field `tag`. So `ae(k:1, tag:9)` and `ae(k:1, tag:8)` are `eq` (same key) but
// structurally DIFFERENT — the exact shape where the retired `:-` unification
// twins diverged from the body's declared `eq`.
const MEMBER_EQ_SRC: &str = r#"
    namespace test.wi580mem
      import anthill.prelude.{Int64, Bool, Eq, PartialEq, List}
      import anthill.prelude.List.{contains, cons, nil}
      import anthill.prelude.PartialEq.{eq}
      sort AE
        entity ae(k: Int64, tag: Int64)
        operation aeq(a: AE, b: AE) -> Bool = eq(a.k, b.k)
        provides PartialEq[T = AE, eq = aeq]
        provides Eq[T = AE]
      end
      -- eq-equal (same key) but STRUCTURALLY DIFFERENT (tag 9 vs 8): the old `:-`
      -- twins answered FALSE (structural unify fails); the body's `eq` says TRUE.
      rule eq_but_diff() :- contains(cons(head: ae(k: 1, tag: 8), tail: nil), ae(k: 1, tag: 9))
      -- different key ⇒ not eq ⇒ not a member.
      rule not_eq() :- contains(cons(head: ae(k: 1, tag: 8), tail: nil), ae(k: 2, tag: 0))
      -- structurally identical ⇒ a member either way.
      rule identical() :- contains(cons(head: ae(k: 1, tag: 8), tail: nil), ae(k: 1, tag: 8))
    end
"#;

fn zero_arg_solutions(kb: &mut KnowledgeBase, pred: &str) -> usize {
    let sym = kb
        .try_resolve_symbol(pred)
        .unwrap_or_else(|| panic!("no symbol {pred}"));
    let goal = kb.alloc(Term::Fn {
        functor: sym,
        pos_args: SmallVec::new(),
        named_args: SmallVec::new(),
    });
    kb.resolve(&[goal], &ResolveConfig::default()).expect("the query types")
        .iter()
        .filter(|s| s.is_definite())
        .count()
}

#[test]
fn wi580_member_uses_declared_eq_not_unification() {
    // WI-580 headline fix: a bare `contains(l, x)` goal is the operation's
    // relational view, DERIVED from the body (routed to `eq(contains(l, x), true)`,
    // decided by the eval bridge using the declared `Eq`), NOT the retired `:-`
    // unification twins. For a custom `Eq` that is not structural equality, the
    // twins gave WRONG answers; the body-derived form is sound.
    let mut kb = load_with(MEMBER_EQ_SRC);

    // The headline case: eq-equal (same key) but structurally different. The
    // retired `:-` twins answered 0 (structural unify `ae(k:1,tag:9)` vs
    // `ae(k:1,tag:8)` fails); the declared `eq(a.k, b.k)` says equal ⇒ member.
    assert_eq!(
        zero_arg_solutions(&mut kb, "test.wi580mem.eq_but_diff"),
        1,
        "member must use the declared `eq` (same key ⇒ member) even though the \
         elements are structurally different — the eq-vs-unification soundness fix",
    );
    // Different key ⇒ not eq ⇒ not a member (sound the other way).
    assert_eq!(
        zero_arg_solutions(&mut kb, "test.wi580mem.not_eq"),
        0,
        "different key ⇒ not eq ⇒ member must be false",
    );
    // Structurally identical ⇒ a member either way (no regression).
    assert_eq!(
        zero_arg_solutions(&mut kb, "test.wi580mem.identical"),
        1,
        "a structurally identical element is still a member",
    );
}

#[test]
fn wi580_member_over_rule_defined_eq_decides() {
    // Completeness guard: an element type whose `eq` is defined by RULES (a carrier
    // `eq` override, NOT an eval-bridge-runnable body) is still decided by `member` —
    // the body's `eq(head, x)` dispatches to the carrier's clauses, which the eval
    // bridge fires by ordinary SLD (kernel-language.md §"= — the semantic equality
    // test"). Confirms the retirement of the `:-` structural twins does NOT strand
    // membership over a rule-defined `eq` as an undecided residual: every ground
    // query below decides DEFINITELY.
    //
    // WI-1092 — THE CLAUSES ARE PREDICATE HEADS, and the fixture's original `<=>`
    // spelling (`rule ceq(red, red) <=> true`) is why. An equation's clause is
    // indexed under the CONNECTIVE, so `ceq` owned none: the sub-proof this test
    // names ran over an empty candidate set, and its three answers came from the
    // structural fast path (`red_in_red`, `blue_in_rb`) and from an empty search
    // read as refutation (`red_in_blue`) — never from `ceq`. All three passed and
    // measured nothing. With predicate heads the dispatch decides them, and
    // `red_in_blue` is a refutation from a definition rather than from its absence.
    let src = r#"
        namespace test.wi580ce
          import anthill.prelude.{Bool, List, Eq, PartialEq}
          import anthill.prelude.List.{contains, cons, nil}
          sort Color
            entity red
            entity blue
            operation ceq(a: Color, b: Color) -> Bool
            rule ceq(red, red) :- true
            rule ceq(blue, blue) :- true
            provides PartialEq[T = Color, eq = ceq]
            provides Eq[T = Color]
          end
          rule red_in_red() :- contains(cons(head: red, tail: nil), red)
          rule red_in_blue() :- contains(cons(head: blue, tail: nil), red)
          rule blue_in_rb() :- contains(cons(head: red, tail: cons(head: blue, tail: nil)), blue)
        end
    "#;
    let mut kb = load_with(src);
    assert_eq!(
        zero_arg_solutions(&mut kb, "test.wi580ce.red_in_red"),
        1,
        "red is a member of [red]"
    );
    assert_eq!(
        zero_arg_solutions(&mut kb, "test.wi580ce.red_in_blue"),
        0,
        "red is NOT a member of [blue]"
    );
    assert_eq!(
        zero_arg_solutions(&mut kb, "test.wi580ce.blue_in_rb"),
        1,
        "blue is a member of [red, blue]"
    );
    // WI-1092 CONTROL, and the one assertion here that a definition-less `ceq` fails:
    // `blue_in_rb` walks PAST a non-matching head (`eq(blue, red)`) before reaching
    // the match, so it needs that first compare DECIDED. Restore the `<=>` fixture
    // above and it suspends instead (WI-1092: an absent definition is not a false
    // one), the walk never reaches `blue`, and this drops to 0. The other two pass
    // either way — `red_in_red` by the structural fast path, `red_in_blue` by empty
    // search or by refutation, which are the same 0.
}

#[test]
fn wi580_member_relational_unground_residualizes_not_wrong() {
    // The dual of the soundness fix (design §5): with the `:-` twins retired, a
    // bare `contains(?l, x)` over an UNGROUND list can no longer be enumerated by
    // structural unification (which was unsound anyway). It routes to
    // `eq(contains(?l, x), true)`, whose eval bridge is ground-gated — so it
    // suspends to a WI-519 residual rather than inventing a definite answer.
    // "Sound checker, not generator."
    let src = r#"
        namespace test.wi580memr
          import anthill.prelude.{Int64, Bool, List}
          import anthill.prelude.List.{contains, cons, nil}
          import anthill.prelude.Option.{some}
          rule contains5(?l: List[Int64]) :- contains(?l, 5)
        end
    "#;
    let mut kb = load_with(src);
    let sym = kb.try_resolve_symbol("test.wi580memr.contains5").unwrap();
    let s = kb.intern("_l");
    let lvid = kb.fresh_var(s);
    let lt = kb.alloc(Term::Var(anthill_core::kb::term::Var::Global(lvid)));
    let goal = kb.alloc(Term::Fn {
        functor: sym,
        pos_args: SmallVec::from_slice(&[lt]),
        named_args: SmallVec::new(),
    });
    let sols = kb.resolve(&[goal], &ResolveConfig::default()).expect("the query types");
    assert!(
        sols.iter().all(|s| !s.is_definite()),
        "an unground relational `contains(?l, 5)` must residualize (undecided), not \
         fabricate a definite list; got {} solution(s), some definite",
        sols.len(),
    );
}
