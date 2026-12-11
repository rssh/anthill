//! WI-582 — explicit typed rule patterns (`?x: T`).
//!
//! The EXPLICIT surface for type-directed rules: a `: T` annotation on a rule
//! LHS pattern variable. Distinct from the IMPLICIT path (WI-292), where a
//! `@[simp]` rule inherits its enclosing sort's `requires`. Here the rule is a
//! bare top-level relation in NO requires-sort, so the implicit guard is
//! inapplicable — the explicit `?x: Summable.T` bound is the deciding guard.
//!
//! Semantics (the desugaring): `keep(?x: Summable.T, ?y) = ?x` MEANS
//! `keep[A](?x: A, ?y) = ?x :- Summable[A]` — `?x` is a value of a sort that
//! provides `Summable`. The loader STRIPS the annotation from the head (so the
//! discrimination tree indexes `keep(?x, ?y)` identically to the untyped form —
//! carrier-neutral, M1) and installs the requirement as a per-variable `Type`
//! constraint keyed by the variable's DeBruijn index
//! (`install_rule_type_bounds`). At fire — the resolver's `apply_eq_rules` at a
//! goal, the typer's `simp_rewrite::try_fire` at a call it types — each matched
//! value's CARRIED type (WI-578, `value_type_term`; at the typer, the type it gave
//! the argument) is checked to provide the spec — firing where it does, suspending
//! (leaving the redex) where it does not or the type is under-determined (never
//! NAF-deciding an undecided guard; WI-067).
//!
//! WI-20261005-KSSA4: the variable is typed `Summable.T`, not `Summable`. A value
//! whose sort provides `Summable` is the `T` of a `Summable`; it is not a
//! `Summable`, in a rule head as in an operation's signature, and the direct
//! spelling is a load error (`a_variable_typed_at_the_spec_itself_is_refused`).

use anthill_core::eval::{self, Interpreter};
use anthill_core::kb::term::{Literal, Term};
use smallvec::SmallVec;

/// A parametric spec sort `Summable` that `Int64` provides (`fact
/// Summable[T = Int64]`) and `Bool` does not, plus an operation `keep[A]` in a
/// PLAIN sort (`Lib`, no `requires`) with a `@[simp]` rule carrying an explicit
/// typed pattern `keep(?x: Summable.T, ?y) = ?x`. Because `Lib` declares no
/// `requires`, the IMPLICIT guard (WI-292) is inapplicable: only the EXPLICIT
/// per-variable bound `?x: Summable.T` gates firing. The annotation is stripped
/// from the head before the typer sees it, so it does not collide with the
/// signature's `x: A`.
///
/// `Int64` and `Bool` both provide `Lib`: `kb.simplify` types its term as a file types an
/// operation body (077 S3.5c, question 2 (a)), and a call of `keep` at a type no provider
/// supplies is refused there, as in a file. So the law is asked at a carrier that provides
/// its spec, and the bound alone decides whether it fires.
const SRC: &str = r#"
namespace test.wi582
  import anthill.prelude.{Int64, Bool, Eq}
  import test.wi582.Lib.{keep}

  sort Summable
    sort T = ?
    requires Eq[T]
  end


  sort Lib
    sort A = ?
    operation {
      keep(x: A, y: A) -> A
    }
    rule {
      keep_id: keep(?x: Summable.T, ?y) <=> ?x @[simp]
    }
  end
end

namespace anthill.prelude.Int64
  import test.wi582.{Summable, Lib}
  provides Summable[T = Int64]
  provides Lib[A = Int64]
  operation keep(x: Int64, y: Int64) -> Int64 = y
end

namespace anthill.prelude.Bool
  import test.wi582.Lib
  provides Lib[A = Bool]
  operation keep(x: Bool, y: Bool) -> Bool = y
end
"#;

#[test]
fn typed_pattern_bound_installed_on_rule() {
    let kb = crate::common::load_kb_with(SRC);
    // The explicit `?x: Summable.T` bound is stripped from the head and recorded
    // as a per-variable Type bound, keyed by the variable's DeBruijn index.
    // The rule's head functor is `Eq.eq` (it is an equation), so look it up by
    // its citation label `keep_id`, not by the `keep` operation symbol.
    let rid = kb
        .rule_id_by_qn("test.wi582.Lib.keep_id")
        .expect("keep_id rule loaded");
    let bounds = kb.rule_type_bounds(rid);
    assert_eq!(
        bounds.len(),
        1,
        "keep must carry exactly one typed-pattern bound (?x: Summable.T); got {bounds:?}",
    );
    // ?x is first in the frame. Its bound's carrier type and dictionary also
    // occupy frame slots, so use the complete arity when reversing the index.
    assert_eq!(
        bounds[0].0,
        kb.rule_arity(rid) - 1,
        "the bound must key ?x's DeBruijn index"
    );
    assert!(
        matches!(
            anthill_core::kb::term_view::TermView::head(&bounds[0].1, &kb),
            anthill_core::kb::term_view::ViewHead::Var(anthill_core::kb::term::Var::DeBruijn(_))
        ),
        "the bound names a real carrier type slot, not the spec instance"
    );
}

#[test]
fn typed_pattern_fires_when_carrier_provides_the_bound() {
    let mut kb = crate::common::load_kb_with(SRC);
    let keep = kb
        .try_resolve_symbol("test.wi582.Lib.keep")
        .expect("keep symbol");
    let five = kb.alloc(Term::Const(Literal::Int(5)));
    let seven = kb.alloc(Term::Const(Literal::Int(7)));
    let term = kb.alloc(Term::Fn {
        functor: keep,
        pos_args: SmallVec::from_slice(&[five, seven]),
        named_args: SmallVec::new(),
    });
    // keep(5, 7): ?x = 5, carried type Int64, which provides Summable → the
    // explicit bound holds → the rule fires → 5. Compare by VALUE (the
    // instantiated RHS carries the matched 5; WI-584).
    let result = kb.simplify(term).expect("the term types");
    assert_eq!(
        kb.get_term(result),
        &Term::Const(Literal::Int(5)),
        "keep must fire over Int64 (which provides Summable): keep(5, 7) → 5; got {:?}",
        kb.get_term(result),
    );
}

#[test]
fn typed_pattern_suspends_when_carrier_lacks_the_bound() {
    let mut kb = crate::common::load_kb_with(SRC);
    let keep = kb
        .try_resolve_symbol("test.wi582.Lib.keep")
        .expect("keep symbol");
    let t = kb.alloc(Term::Const(Literal::Bool(true)));
    let f = kb.alloc(Term::Const(Literal::Bool(false)));
    let term = kb.alloc(Term::Fn {
        functor: keep,
        pos_args: SmallVec::from_slice(&[t, f]),
        named_args: SmallVec::new(),
    });
    // keep(true, false): ?x = true, carried type Bool, which does NOT provide
    // Summable → the explicit bound fails → the rule does NOT fire (the redex is
    // left intact). Firing here would erase a call whose `?x: Summable.T` is unmet.
    assert_eq!(
        kb.simplify(term).expect("the term types"),
        term,
        "keep must NOT fire over Bool (which lacks Summable): keep(true, false) is left intact",
    );
}

/// [`SRC`] with `keep`'s two arguments at two types, `keep(x: A, y: B)`, provided at
/// `(Int64, Bool)` and at `(Bool, Int64)`: a typed call of `keep(x: A, y: A)` holds its two
/// arguments at one type, so it cannot tell `?x` from `?y`.
const SRC_SIB: &str = r#"
namespace test.wi582sib
  import anthill.prelude.{Int64, Bool, Eq}
  import test.wi582sib.Lib.{keep}

  sort Summable
    sort T = ?
    requires Eq[T]
  end


  sort Lib
    sort A = ?
    sort B = ?
    operation {
      keep(x: A, y: B) -> A
    }
    rule {
      keep_id: keep(?x: Summable.T, ?y) <=> ?x @[simp]
    }
  end
end

namespace anthill.prelude.Int64
  import test.wi582sib.{Summable, Lib}
  provides Summable[T = Int64]
  provides Lib[A = Int64, B = Bool]
  operation keep(x: Int64, y: Bool) -> Int64 = x
end

namespace anthill.prelude.Bool
  import test.wi582sib.Lib
  provides Lib[A = Bool, B = Int64]
  operation keep(x: Bool, y: Int64) -> Bool = x
end
"#;

#[test]
fn typed_pattern_checks_the_annotated_variable_not_a_sibling() {
    // MIXED-type arguments: the bound is on ?x (the first arg). A wrong-variable
    // bug — e.g. a DeBruijn-index mismatch that reads ?y instead of ?x — would
    // invert both assertions. Same-typed args (5,7 / true,false) cannot catch it.
    let mut kb = crate::common::load_kb_with(SRC_SIB);
    let keep = kb
        .try_resolve_symbol("test.wi582sib.Lib.keep")
        .expect("keep symbol");
    // keep(5, true): ?x = 5 (Int64 provides Summable) → FIRES to 5, regardless of
    // ?y = true (Bool, which does NOT provide Summable). The guard is on ?x only.
    let five = kb.alloc(Term::Const(Literal::Int(5)));
    let tru = kb.alloc(Term::Const(Literal::Bool(true)));
    let fire = kb.alloc(Term::Fn {
        functor: keep,
        pos_args: SmallVec::from_slice(&[five, tru]),
        named_args: SmallVec::new(),
    });
    let fire_res = kb.simplify(fire).expect("the term types");
    assert_eq!(
        kb.get_term(fire_res),
        &Term::Const(Literal::Int(5)),
        "guard is on ?x: keep(5, true) must fire on ?x=Int64 (ignoring ?y=Bool); got {:?}",
        kb.get_term(fire_res),
    );
    // keep(true, 5): ?x = true (Bool lacks Summable) → SUSPENDS, even though
    // ?y = 5 (Int64) provides it. A bug reading ?y would wrongly fire here.
    let tru2 = kb.alloc(Term::Const(Literal::Bool(true)));
    let five2 = kb.alloc(Term::Const(Literal::Int(5)));
    let susp = kb.alloc(Term::Fn {
        functor: keep,
        pos_args: SmallVec::from_slice(&[tru2, five2]),
        named_args: SmallVec::new(),
    });
    assert_eq!(
        kb.simplify(susp).expect("the term types"),
        susp,
        "guard is on ?x: keep(true, 5) must suspend on ?x=Bool (ignoring ?y=Int64)",
    );
}

/// The `[T]` type-variable-introducer form `keep[T](?x: T, ?y) = ?x :- Summable[T]`
/// — the verbose spelling of the inline `keep(?x: Summable.T, ?y) = ?x`. The loader
/// desugars it: the head introduces `T`, the guard `:- Summable[T]` bounds it, and
/// `?x: T` folds to the requirement of `Summable`. It must load and fire identically.
const SRC_TP: &str = r#"
namespace test.wi582tp
  import anthill.prelude.{Int64, Bool, Eq}
  import test.wi582tp.Lib.{keep}

  sort Summable
    sort T = ?
    requires Eq[T]
  end


  sort Lib
    sort A = ?
    operation {
      keep(x: A, y: A) -> A
    }
    rule {
      keep_id: keep[T](?x: T, ?y) <=> ?x :- Summable[T] @[simp]
    }
  end
end

namespace anthill.prelude.Int64
  import test.wi582tp.{Summable, Lib}
  provides Summable[T = Int64]
  provides Lib[A = Int64]
  operation keep(x: Int64, y: Int64) -> Int64 = y
end

namespace anthill.prelude.Bool
  import test.wi582tp.Lib
  provides Lib[A = Bool]
  operation keep(x: Bool, y: Bool) -> Bool = y
end
"#;

#[test]
fn tparam_form_folds_guard_into_bound_and_fires() {
    let mut kb = crate::common::load_kb_with(SRC_TP);
    // Desugared: the head-introduced `T` bounded by `:- Summable[T]` folds into
    // the requirement on `?x`, installed as the single per-variable bound.
    let rid = kb
        .rule_id_by_qn("test.wi582tp.Lib.keep_id")
        .expect("keep_id rule loaded");
    let bounds = kb.rule_type_bounds(rid);
    assert_eq!(
        bounds.len(),
        1,
        "the [T] form must install one folded bound on ?x; got {bounds:?}",
    );
    // The value, carrier type and dictionary slots share one reversed frame.
    assert_eq!(
        bounds[0].0,
        kb.rule_arity(rid) - 1,
        "the bound keys ?x in the frame including its carrier type variable"
    );

    let keep = kb
        .try_resolve_symbol("test.wi582tp.Lib.keep")
        .expect("keep symbol");
    // Fires over Int64 (provides Summable).
    let five = kb.alloc(Term::Const(Literal::Int(5)));
    let seven = kb.alloc(Term::Const(Literal::Int(7)));
    let pos = kb.alloc(Term::Fn {
        functor: keep,
        pos_args: SmallVec::from_slice(&[five, seven]),
        named_args: SmallVec::new(),
    });
    let pos_res = kb.simplify(pos).expect("the term types");
    assert_eq!(
        kb.get_term(pos_res),
        &Term::Const(Literal::Int(5)),
        "[T] form must fire over Int64: keep(5, 7) → 5; got {:?}",
        kb.get_term(pos_res),
    );
    // Suspends over Bool (does not provide Summable).
    let t = kb.alloc(Term::Const(Literal::Bool(true)));
    let f = kb.alloc(Term::Const(Literal::Bool(false)));
    let neg = kb.alloc(Term::Fn {
        functor: keep,
        pos_args: SmallVec::from_slice(&[t, f]),
        named_args: SmallVec::new(),
    });
    assert_eq!(
        kb.simplify(neg).expect("the term types"),
        neg,
        "[T] form must NOT fire over Bool: keep(true, false) left intact",
    );
}

/// The same rule with the variable typed at the spec itself. `Summable` is a spec
/// over its parameter `T`: a value whose sort provides it is not a `Summable`, so
/// the bound could match nothing. The load says so and names both repairs.
const SRC_DIRECT: &str = r#"
namespace test.wi582direct
  import anthill.prelude.{Int64, Bool, Eq}
  import test.wi582direct.Lib.{keep}

  sort Summable
    sort T = ?
    requires Eq[T]
  end


  sort Lib
    sort A = ?
    operation {
      keep(x: A, y: A) -> A
    }
    rule {
      keep_id: keep(?x: Summable, ?y) <=> ?x @[simp]
    }
  end
end

namespace anthill.prelude.Int64
  import test.wi582direct.Summable
  provides Summable[T = Int64]
end
"#;

/// A WRITTEN `domain` GOAL AT THE SPEC WAS THE SAME QUESTION, asked in a body: is the matched
/// value a `Summable`? No value is — `Int64` provides it, and is its `T` — so the goal
/// held of nothing and was refused where it was written (WI-20261005-KSSA4). It answered by
/// provision before that: `d(?b)` held of the row whose first column is an `Int64`.
///
/// 077 S3b step 2 (user, 2026-12-10): the kernel's `domain` is not written in a program, and the
/// goal is refused at its place whatever its type. At the spec it names no `check` to write:
/// written bare, `Summable` leaves its parameter `T` unwritten, and `Summable[T = Int64]` has no
/// `SortDomain`.
///
/// THE CONTROL is the bound spelling of what the goal meant, `d[A](?a: A, ?b) … :-
/// Summable[A]`, which loads and answers the `Int64` row where the query fixes `A` — `d(1,
/// ?b)` is `10`, `d(true, ?b)` is refused, nothing providing `Summable` at `Bool` (a query is
/// typed where it is read, proposal 073 §6.2). FAILS with the refusal backed out
/// (`refuse_written_type_test`): the program loads.
#[test]
fn a_written_domain_goal_at_the_spec_is_refused() {
    let program = |rule: &str| {
        format!(
            r#"
namespace test.wi582domain
  import anthill.prelude.{{Int64, Bool}}
  import anthill.kernel.{{domain}}

  sort Summable
    sort T = ?
    operation zero() -> T
  end

  fact src(1, 10)
  fact src(true, 20)

  {rule}
end

namespace anthill.prelude.Int64
  import test.wi582domain.Summable
  provides Summable[T = Int64]
end
"#
        )
    };
    for (bound, why) in [
        ("Summable", "at `Summable`, which leaves its parameter `T` unwritten"),
        ("Summable[T = Int64]", "at `Summable[T = Int64]`, which has no `SortDomain`, so no `check` tests it"),
    ] {
        let errs = crate::common::load_errors_of(&program(&format!(
            "rule d(?b) :- src(?a, ?b), domain(?a, {bound})\n  rule outd(?b) :- d(?b)"
        )));
        assert_eq!(errs.len(), 1, "one refusal, at the goal; got {errs:#?}");
        assert!(
            errs[0].starts_with("14:30: ")
                && errs[0].contains(
                    "got `anthill.kernel.domain`, the kernel's own test, which a program does not write"
                )
                && errs[0].contains(why),
            "the refusal says why no `check` is named; got {}",
            errs[0],
        );
    }
    let mut kb = crate::common::load_kb_with(&program(
        "rule d[A](?a: A, ?b) :- src(?a, ?b), Summable[A]",
    ));
    assert_eq!(crate::common::pattern_last_ints(&mut kb, "test.wi582domain.d(1, ?b)"), [10]);
    crate::common::assert_refused_naming(
        &crate::common::query_pattern_refusals(&mut kb, "test.wi582domain.d(true, ?b)"),
        &["Summable"],
        "the bound spelling at the `Bool` row",
    );
}

#[test]
fn a_variable_typed_at_the_spec_itself_is_refused() {
    let errs = crate::common::load_errors_of(SRC_DIRECT);
    assert_eq!(errs.len(), 1, "one refusal, at the bound; got {errs:#?}");
    let e = &errs[0];
    assert!(
        e.contains("a rule variable is typed `test.wi582direct.Summable`")
            && e.contains("Write `test.wi582direct.Summable.T`")
            && e.contains(":- test.wi582direct.Summable[A]"),
        "the refusal names the spec, the member spelling and the introducer; got {e}",
    );
}

// ── the bound is a requirement wherever it is read ───────────────────────────────────

/// `Summable` over its parameter, provided by `Int64`; `body` follows inside the namespace.
fn summable(ns: &str, imports: &str, body: &str) -> String {
    format!(
        r#"
namespace {ns}
  import anthill.prelude.{{Int64, Bool, String}}
{imports}
  sort Summable
    sort T = ?
    operation plus(a: T, b: T) -> T
  end
{body}
end

namespace anthill.prelude.Int64
  import {ns}.Summable
  provides Summable[T = Int64]
  operation plus(a: Int64, b: Int64) -> Int64 = a + b
end
"#
    )
}

/// A COLUMN BOUNDED BY `Summable.T` IS CITED WITH A PROVIDER'S VALUE. `keep(1)` applies the
/// relation to its first column from an operation body, and the argument is checked
/// against the bound the rule stores — a requirement, which an `Int64` meets. Compared as
/// a value's type, the citation was refused ("argument binding column `x` has an
/// incompatible type") and no spelling of the bound could be applied from functional code.
///
/// FAILS with the citation's compare made outside `spec_as_its_providers`: a load error.
/// The bare reference `keep.takeN(5)` leaves the column's type open, and its rows are an
/// `Int64` and a `Bool`: no caller passes the requirement, so it is refused at load (proposal
/// 073 §6.2), where it read each row's dictionary from the value.
#[test]
fn a_bounded_column_is_cited_with_a_providers_value() {
    let ns = "test.wi582cite";
    let src = summable(
        ns,
        "  import anthill.prelude.{List, Error}\n  import anthill.prelude.List.{length}\n",
        "  fact src(1, 10)\n  fact src(true, 20)\n  \
         rule keep(?x: Summable.T, ?y) :- src(?x, ?y)\n  \
         operation cited() -> Int64 effects Error = length(keep(1).takeN(5))\n",
    );
    assert_eq!(crate::common::run_int64(&src, &format!("{ns}.cited")), Ok(1));
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&src.replace(
            "operation cited()",
            "operation whole() -> Int64 effects Error = length(keep.takeN(5))\n  operation cited()",
        )),
        &["`test.wi582cite.Summable[T = ?]`", "leaves the type it is at open"],
        "a bare citation leaving the column's requirement open",
    );
}

/// A BOUND WITH A SLOT LEFT OPEN STILL ANSWERS. `?p: Pair[A = Summable.T]` writes no `B`:
/// the bound holds the requirement beside a type variable, and is pinned to the matched
/// value before it is compared. Pinned as a value's type, the requirement refuted every
/// provider and the rule answered nothing, in silence, where the twin with `B` written
/// answered the row.
///
/// FAILS with the pin made outside `spec_as_its_providers` (`pin_bound`): no answer. The
/// twin with every slot written passes either way.
#[test]
fn a_bound_with_a_slot_left_open_still_answers() {
    let ns = "test.wi582open";
    let mut kb = crate::common::load_kb_with(&summable(
        ns,
        "  import anthill.prelude.Pair\n  import anthill.prelude.Pair.{pair}\n",
        "  fact src(pair(1, \"a\"))\n  fact src(pair(true, \"b\"))\n  \
         rule keepOpen(?p: Pair[A = Summable.T]) :- src(?p)\n  \
         rule keepFull(?p: Pair[A = Summable.T, B = String]) :- src(?p)",
    ));
    // Asked at each pair, a query being typed where it is read (proposal 073 §6.2): the one
    // whose first component is an `Int64` holds, and the `Bool` one is refused.
    for rule in ["keepOpen", "keepFull"] {
        assert_eq!(
            crate::common::pattern_hits(&mut kb, &format!("{ns}.{rule}(anthill.prelude.Pair.pair(1, \"a\"))")),
            1,
            "`{rule}` holds of the pair whose first component is an `Int64`",
        );
        crate::common::assert_refused_naming(
            &crate::common::query_pattern_refusals(
                &mut kb,
                &format!("{ns}.{rule}(anthill.prelude.Pair.pair(true, \"b\"))"),
            ),
            &["Summable"],
            rule,
        );
    }
}

/// A ROW'S LABEL INSIDE A BOUND IS NOT WHAT THE VARIABLE IS TYPED AT. `?a: (Int64) -> Int64
/// @ {Error[String]}` types `?a` at an arrow; `Error` is a label of its row, and the rule
/// loads as it did. Walked like any sort written in the bound, the label was refused: "a
/// rule variable is typed `anthill.prelude.Error`, a spec over its parameter `T`".
///
/// THE CONTROL is a spec standing where a type does inside the same arrow, which is
/// refused. A LOAD VERDICT ONLY — no fact holds a function for the bound to be matched
/// against (a fact's `Int64` there is refused at load, 068-implementation §6.2, decision 3).
/// FAILS with effect rows walked (`collect_sorts_written_as_types`): refused.
#[test]
fn a_row_label_inside_a_bound_is_no_variables_type() {
    let ns = "test.wi582row";
    let program = |bound: &str| {
        summable(
            ns,
            "  import anthill.prelude.Error\n",
            &format!(
                "  rule g(?a: {bound}, ?b: Int64) :- ?b <=> 10\n  \
                 rule outg(?b) :- g(?a, ?b)"
            ),
        )
    };
    let errs = crate::common::load_errors_of(&program("(Int64) -> Int64 @ {Error[String]}"));
    assert!(errs.is_empty(), "a row label is not a variable's type: {errs:#?}");
    let errs = crate::common::load_errors_of(&program("(Summable) -> Int64"));
    assert_eq!(errs.len(), 1, "one refusal, at the bound; got {errs:#?}");
    assert!(
        errs[0].contains(&format!("a rule variable is typed `{ns}.Summable`")),
        "a spec standing as an arrow's parameter is refused; got {}",
        errs[0],
    );
}

/// AN ALIAS OF THE SPEC IS REFUSED AS THE SPEC IS. `sort Sum1 = Summable` and `sort Sums =
/// List[T = Summable]` are the same types under other names; a variable typed at either is
/// typed at the spec. Classified as written, both loaded and answered by provision.
///
/// FAILS with the alias not read through (`check_rule_sort_uses`): both rules load.
#[test]
fn an_alias_of_the_spec_is_refused_as_the_spec_is() {
    let ns = "test.wi582alias";
    let errs = crate::common::load_errors_of(&summable(
        ns,
        "  import anthill.prelude.List\n",
        "  sort Sums = List[T = Summable]\n  sort Sum1 = Summable\n  \
         fact src([1, 2])\n  fact one(1)\n  \
         rule r(?xs: Sums) :- src(?xs)\n  rule direct(?x: Sum1) :- one(?x)",
    ));
    assert_eq!(errs.len(), 2, "one refusal for each rule; got {errs:#?}");
    for e in &errs {
        assert!(
            e.contains(&format!("a rule variable is typed `{ns}.Summable`")),
            "the refusal names the spec the alias stands for; got {e}",
        );
    }
}

/// A `domain` GOAL IN A CONSTRAINT IS THE SAME GOAL. `constraint c: false :- one(?x),
/// domain(?x, Summable)` asks of a value what a rule body's goal asks. Recorded only where a rule
/// was loaded, it once loaded there and held by provision. 077 S3b step 2 refuses the kernel's
/// `domain` written anywhere, a constraint's body as a rule's: at its place, naming no `check`,
/// since `Summable` leaves its parameter `T` unwritten.
///
/// FAILS with the refusal backed out (`refuse_written_type_test`): the program loads.
#[test]
fn a_domain_goal_in_a_constraint_is_refused_too() {
    let ns = "test.wi582constraint";
    let errs = crate::common::load_errors_of(&summable(
        ns,
        "  import anthill.kernel.{domain}\n",
        "  fact one(true)\n  constraint no_summable_ones: false\n    :- one(?x), domain(?x, Summable)",
    ));
    assert_eq!(errs.len(), 1, "one refusal, at the goal; got {errs:#?}");
    assert!(
        errs[0].starts_with("12:17: ")
            && errs[0].contains(
                "got `anthill.kernel.domain`, the kernel's own test, which a program does not write, \
                 at `Summable`, which leaves its parameter `T` unwritten"
            ),
        "the refusal is at the goal, and says why no `check` is named; got {}",
        errs[0],
    );
}

/// 8DXVK closes KSSA4's temporary refusal: an aliased member retains the instance
/// rather than dropping Out. Both spellings execute and admit only the integer.
/// Backing out 8DXVK refuses the member half; the introducer remains a control.
#[test]
fn a_member_through_an_alias_retains_the_members_it_fixes() {
    let ns = "test.wi582aliasmember";
    let program = |rule: &str| {
        format!(
            r#"
namespace {ns}
  import anthill.prelude.{{Int64, String}}

  sort Tagger
    sort C = ?
    sort Out = ?
    operation tag(x: C) -> Out
  end
  sort IntTagger = Tagger[Out = Int64]

  fact item(1)
  fact item("s")
  {rule}
end

namespace anthill.prelude.Int64
  import {ns}.Tagger
  provides Tagger[C = Int64, Out = Int64]
  operation tag(x: Int64) -> Int64 = x
end

namespace anthill.prelude.String
  import {ns}.Tagger
  import anthill.prelude.String
  provides Tagger[C = String, Out = String]
  operation tag(x: String) -> String = x
end
"#
        )
    };
    for rule in [
        "rule ints(?x: IntTagger.C) :- item(?x)",
        "rule ints[A](?x: A) :- item(?x), IntTagger[A]",
    ] {
        // Asked at each item, a query being typed where it is read (073 §6.2): the `Int64`
        // item holds, and the `String` one is refused, its provision's `Out` not `Int64`.
        let mut kb = crate::common::load_kb_with(&program(rule));
        assert_eq!(crate::common::pattern_hits(&mut kb, &format!("{ns}.ints(1)")), 1, "{rule}");
        crate::common::assert_refused_naming(
            &crate::common::query_pattern_refusals(&mut kb, &format!("{ns}.ints(\"s\")")),
            &["Tagger"],
            rule,
        );
    }
}

/// THE MEMBER NAMED IS THE ONE A PROVIDER IS. `Tagger`'s operations receive on `C`, so a
/// sort that provides `Tagger` is its `C`: `?x: Tagger.Out` asks for a provider through a
/// member no provider is, and is refused naming `Tagger.C` — which holds of both items.
/// `Stream` receives on itself, so no member of it stands for a provider: `?x: Stream.T` is
/// refused the other way, and the variable typed `Stream` holds of the list.
///
/// Each refusal names a spelling, and the spelling is run. FAILS with a rule head's
/// members not recorded (`RuleSortSite::HeadMember`): both rules load.
#[test]
fn a_member_that_is_not_the_carrier_is_refused_naming_the_spelling_that_is() {
    let ns = "test.wi582member";
    let program = |rules: &str| {
        format!(
            r#"
namespace {ns}
  import anthill.prelude.{{Int64, String, Stream, List}}

  sort Tagger
    sort C = ?
    sort Out = ?
    operation tag(x: C) -> Out
  end

  fact item(1)
  fact item("s")
  fact listed([1, 2])
  fact listed(7)
  {rules}
end

namespace anthill.prelude.Int64
  import {ns}.Tagger
  provides Tagger[C = Int64, Out = Int64]
  operation tag(x: Int64) -> Int64 = x
end

namespace anthill.prelude.String
  import {ns}.Tagger
  import anthill.prelude.String
  provides Tagger[C = String, Out = String]
  operation tag(x: String) -> String = x
end
"#
        )
    };
    let errs = crate::common::load_errors_of(&program("rule outs(?x: Tagger.Out) :- item(?x)"));
    assert_eq!(errs.len(), 1, "one refusal, at the member; got {errs:#?}");
    assert!(
        errs[0].contains(&format!("`{ns}.Tagger.Out` in a rule head requires `{ns}.Tagger`"))
            && errs[0].contains("is its `C`, not its `Out`")
            && errs[0].contains(&format!("write `{ns}.Tagger.C`")),
        "the refusal names the member a provider is; got {}",
        errs[0],
    );
    let errs = crate::common::load_errors_of(&program("rule elems(?x: Stream.T) :- listed(?x)"));
    assert_eq!(errs.len(), 1, "one refusal, at the member; got {errs:#?}");
    assert!(
        errs[0].contains("`anthill.prelude.Stream.T` in a rule head")
            && errs[0].contains("is not a spec over a parameter")
            && errs[0].contains("Type the variable `anthill.prelude.Stream`"),
        "the refusal says the sort is its own carrier; got {}",
        errs[0],
    );
    let mut kb = crate::common::load_kb_with(&program(
        "rule taggers(?x: Tagger.C) :- item(?x)\n  rule streams(?x: Stream) :- listed(?x)",
    ));
    // Both items' sorts provide `Tagger`: each query, typed at its item, holds (073 §6.2).
    for item in ["1", "\"s\""] {
        assert_eq!(crate::common::pattern_hits(&mut kb, &format!("{ns}.taggers({item})")), 1, "{item}");
    }
    // 077 S3.5c: asked bare, `streams(?r)` is refused where it is asked, as a file refuses it —
    // no caller passes the query's `?r` a provider of `Stream`. It answered the list before,
    // typed by no load. Asked at the list's type, it answers what a file's clause asking it there
    // answers — nothing: the column at `Stream` holds an instance, and `listed`'s rows are plain
    // values (a gap older than S3.5c, recorded in 077's "S3.5c — built").
    let refused = crate::common::try_query_unary(&mut kb, &format!("{ns}.streams"))
        .expect_err("a bare `streams(?r)` leaves its `Stream` to no caller");
    assert!(refused.to_string().contains("provides `Stream`"), "{refused}");
    let streams = crate::common::pattern_unary(
        &mut kb,
        &format!("{ns}.streams(?r: anthill.prelude.List[T = anthill.prelude.Int64])"),
    );
    let mut twin = crate::common::load_kb_with(&program(
        "rule streams(?x: Stream) :- listed(?x)\n  rule viaList(?r: List[T = Int64]) :- streams(?r)",
    ));
    let via_list = crate::common::shown_rows(&mut twin, &format!("{ns}.viaList"));
    assert_eq!((streams.len(), via_list.len()), (0, 0), "the query and its clause twin: {streams:?} {via_list:?}");
}

/// A TYPED EQUATION AT A CALL THE TYPER TYPES. The typer's `simp_rewrite::try_fire` reads
/// the bounds through `typed_pattern_bounds_hold`, the resolver's predicate, against the
/// type it gave each argument. It used to skip every bound-carrying rule, so none of these
/// calls was rewritten: `keep` and `sizes`, which the equations alone define, failed when
/// they ran (`OperationBodyMissing`), and `pick` ran its body.
const SRC_CALL: &str = r#"
namespace test.wi582call
  import anthill.prelude.{Int64, Bool, Eq, List}

  sort Summable
    sort T = ?
    requires Eq[T]
  end

  -- No body: the equation is the definition.
  operation keep[A](x: A, y: A) -> A
  rule keep(?x: Summable.T, ?y) <=> ?x @[simp]

  -- A body, which answers `y` where the equation, answering `x`, does not fire.
  operation pick[A](x: A, y: A) -> A = y
  rule pick(?x: Summable.T, ?y) <=> ?x @[simp]

  -- A concrete bound, and one whose variable the other column's match fixes.
  operation lens(x: List[T = Int64]) -> Int64
  rule lens(?x: List[T = Int64]) <=> 1 @[simp]
  operation sizes(x: List[T = Int64], y: List[T = Int64]) -> Int64
  rule sizes(?x: List, ?y: List[T = x.T]) <=> 2 @[simp]

  rule viaGoal(?v) :- ?v <=> keep(5, 7)

  sort Driver
    operation kept() -> Int64 = keep(5, 7)
    operation picked() -> Int64 = pick(5, 7)
    operation notPicked() -> Bool = pick(true, false)
    operation lensOfEmpty() -> Int64 = lens([])
    operation sized() -> Int64 = sizes([1], [2])
  end
end

namespace anthill.prelude.Int64
  import test.wi582call.Summable
  provides Summable[T = Int64]
end
"#;

/// The Driver operation's answer, as the `Int64` it should be, or what it was instead.
fn driver_int(interp: &mut Interpreter, op: &str) -> Result<i64, String> {
    match interp.call(&format!("test.wi582call.Driver.{op}"), &eval::HostValue::all(&[])) {
        Ok(h) => match h.value {
            eval::Value::Int(n) => Ok(n),
            other => Err(format!("not an Int64: {other:?}")),
        },
        Err(e) => Err(format!("{e:?}")),
    }
}

/// BACK-OUT (the typer's skip restored, `simp_rewrite::try_fire`): `kept`, `lensOfEmpty`
/// and `sized` fail with `OperationBodyMissing`, and `picked` answers 7, the body's.
/// `notPicked` is the CONTROL and passes either way, by design: `Bool` provides no
/// `Summable`, so the equation does not fire and `pick`'s body answers `false`.
#[test]
fn a_typed_equation_rewrites_a_call_in_an_operation_body() {
    let mut interp = crate::common::interp_for(SRC_CALL);
    assert_eq!(driver_int(&mut interp, "kept"), Ok(5), "`keep(5, 7)`");
    assert_eq!(driver_int(&mut interp, "picked"), Ok(5), "`pick(5, 7)`");
    assert_eq!(
        driver_int(&mut interp, "lensOfEmpty"),
        Ok(1),
        "`lens([])`: the signature's `List[T = Int64]` holds of `[]`",
    );
    assert_eq!(
        driver_int(&mut interp, "sized"),
        Ok(2),
        "`sizes([1], [2])`: `y`'s bound is read at the `T` `x`'s match fixed",
    );
    let not_picked = interp
        .call("test.wi582call.Driver.notPicked", &eval::HostValue::all(&[]))
        .map(|h| h.value);
    assert!(
        matches!(not_picked, Ok(eval::Value::Bool(false))),
        "`pick(true, false)` runs the body, as `Bool` provides no `Summable`: got {not_picked:?}",
    );
}

/// A call in a rule body is typed as an operation body is (kernel-language §5.3), and the
/// clause stores the rewritten call. BACK-OUT: one answer, an open `?_`, as the call was
/// stored as written and `keep` has no body.
#[test]
fn a_typed_equation_rewrites_a_call_in_a_rule_body() {
    let mut kb = crate::common::load_kb_with(SRC_CALL);
    let answers = crate::common::query_unary(&mut kb, "test.wi582call.viaGoal");
    assert!(
        matches!(answers.as_slice(), [(eval::Value::Int(5), true)]),
        "`?v <=> keep(5, 7)` answers 5, definitely: got {answers:?}",
    );
}

/// A typed equation whose replacement calls through the requirement its bound names, at
/// both firing sites. The TYPER splices the right-hand side as written and types it at the
/// call: in a rule body `double(5)` is stored as `Summable.plus(5, 5)` (MEASURED), and the
/// goal runs it through `Int64`'s provider, 10; an operation body is rewritten the same way
/// (`simp_defined_call_test`, with a later load's calls). The RESOLVER's rewriter, driven
/// alone on an occurrence whose `5` carries the type a typing gives it, splices the copy the
/// load wove for it, which reads the requirement's dictionary: it runs to 10. `kb.simplify`
/// types its term first (077 S3.5c, question 2 (a)), so there it is the typer that fires, as at
/// the rule body: `kb.simplify(double(5))` is `Summable.plus(5, 5)`.
/// 077 S3.5e (question 2 (a); taken by default 22): the rewriter binds `?x`'s type at the type the
/// typer stamped, never at one read off the value, so a term no typing reached is not rewritten.
/// Before S3.5e this row asserted the rewriter fired on the raw term `double(5)`, reading `Int64`
/// off `5`, and that it ran to 10. FAILS with the rewriter binding off an unstamped value again
/// (R4): the raw term is rewritten (MEASURED 2026-12-09). The stamped occurrence fires either way, by design.
/// BACK-OUTS, MEASURED: the typer skipping typed rules, as before 688b13c0d, fails this row
/// at the rule body; the resolver splicing the written right-hand side fails it at the
/// rewriter's term, `OperationBodyMissing` for `Summable.plus` (measured through
/// `kb.simplify`, before it typed its term). The typer splicing the resolver's copy passes
/// it, by design: a rule body of the equation's own load is typed before the weave
/// (`simp_defined_call_test`'s back-out (3) fails the operation body and the later load).
/// 077 S3.5c item 5's back-outs, MEASURED 2026-12-06: `kb.simplify` rewriting its term untyped,
/// or rewriting the term as handed in after typing it, fails this row at `kb.simplify`: the
/// resolver's rewrite of the raw term is not the typer's `Summable.plus(5, 5)`.
#[test]
fn a_typed_equation_calling_through_its_requirement_rewrites_at_both_sites() {
    let mut interp = crate::common::interp_for(
        r#"
namespace test.wi582woven
  import anthill.prelude.{Int64, Eq}

  sort Summable
    sort T = ?
    requires Eq[T]
    operation plus(a: T, b: T) -> T
  end

  operation double[A](x: A) -> A
  rule double(?x: Summable.T) <=> Summable.plus(?x, ?x) @[simp]

  rule viaGoal(?v) :- ?v <=> double(5)
end

namespace anthill.prelude.Int64
  import test.wi582woven.Summable
  provides Summable[T = Int64]
  operation plus(a: Int64, b: Int64) -> Int64 = a + b
end
"#,
    );
    let answers = crate::common::query_unary(interp.kb_mut(), "test.wi582woven.viaGoal");
    assert!(
        matches!(answers.as_slice(), [(eval::Value::Int(10), true)]),
        "`Summable.plus(5, 5)` through `Int64`'s provider: got {answers:?}",
    );
    let kb = interp.kb_mut();
    let double = kb.try_resolve_symbol("test.wi582woven.double").expect("double");
    let five = kb.alloc(Term::Const(Literal::Int(5)));
    let term = kb.alloc(Term::Fn {
        functor: double,
        pos_args: SmallVec::from_slice(&[five]),
        named_args: SmallVec::new(),
    });
    let simplified = kb.simplify(term).expect("the term types");
    let plus = kb.try_resolve_symbol("test.wi582woven.Summable.plus").expect("plus");
    assert!(
        matches!(kb.get_term(simplified), Term::Fn { functor, pos_args, named_args }
            if *functor == plus && pos_args.as_slice() == [five, five] && named_args.is_empty()),
        "`kb.simplify(double(5))` is the typer's rewrite, `Summable.plus(5, 5)`: got {:?}",
        kb.get_term(simplified),
    );
    let limit = kb.simp_limit();
    let (raw, raw_changes) = kb.apply_eq_rules(
        &eval::Value::term(term),
        limit,
        &anthill_core::kb::subst::Substitution::new(),
    );
    assert!(
        raw_changes.is_empty() && raw.expect_term() == term,
        "a raw `double(5)` binds no type: the resolver's rewriter does not apply the equation",
    );
    let redex = anthill_core::kb::node_occurrence::materialize_from_handle(kb, term);
    let anthill_core::kb::node_occurrence::Expr::Apply { pos_args, .. } =
        redex.as_expr().expect("`double(5)` is a call")
    else {
        panic!("`double(5)` is an application: {:?}", redex.as_expr())
    };
    let int64 = kb.try_resolve_symbol("anthill.prelude.Int64").expect("Int64");
    let int64 = kb.alloc(Term::Ref(int64));
    pos_args[0].set_inferred_type(eval::Value::term(int64));
    let (rewritten, changes) = kb.apply_eq_rules(
        &eval::Value::Node(redex),
        limit,
        &anthill_core::kb::subst::Substitution::new(),
    );
    assert!(!changes.is_empty(), "the resolver's rewriter fires `double(5)` where `5` is typed `Int64`");
    let rewritten = anthill_core::kb::node_occurrence::value_to_term(kb, &rewritten)
        .expect("the rewritten call has a term");
    let value = interp.run_with_requirements(rewritten, SmallVec::new());
    assert!(
        matches!(value, Ok(eval::Value::Int(10))),
        "`double(5)` rewritten by the resolver runs to 10: got {value:?}",
    );
}
