//! 8DXVK: retain instance bindings and validate source-written domain queries.
//! Back-out: this small binary plus WI-582 and dictionary/carrier controls had
//! 199 passed, 2 ignored; reverting production changes gave 193 passed, 6 failed.
//! The five capability regressions here and WI-582 alias member fail without the fix.
//! Operation-free Marker and invalid-binding cases pass either way as controls.
//! 077 S3b step 2 refuses the kernel's `domain` wherever a program or a host writes it: the two
//! domain query rows are rows of that refusal now, and ask membership through a typed column.

use crate::common::{load_kb_with, pattern_last_ints};
use anthill_core::kb::KnowledgeBase;

/// `answer(?y) :- keep(?x, ?y)` over `src(red(), 10)` and `src(blue(), 20)` is refused at
/// load: `?x` is a `Red` in one fact and a `Blue` in the other, so no caller can pass `keep`
/// its requirement, and none is read from the value (proposal 073 §6.2). The rows ask `keep`
/// at each value instead, where the query's own type builds the dictionary.
fn answer_is_refused(keep: &str) {
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&tagger(&format!("{keep}\n rule answer(?y) :- keep(?x, ?y)"))),
        &["answer.body", "`Tagger`"],
        keep,
    );
}

/// The query `keep(<value>, ?y)` is refused where it is read: no provider answers the
/// instance the guard writes at that value's type.
fn refused_at(kb: &mut KnowledgeBase, value: &str) {
    crate::common::assert_refused_naming(
        &crate::common::query_pattern_refusals(kb, &format!("test.dxvkTag.keep({value}, ?y)")),
        &["Tagger"],
        value,
    );
}

fn source(provision: bool, rule: &str) -> String {
    source_with("", "", provision, rule)
}

/// `source`, with `Marker` declaring `operation` (and `Int64`'s provision `member`): a sort with
/// operations is a spec over its parameter, where an operation-free one has values of its own,
/// its providers' (proposal 074 §2, decided with the user 2026-11-14).
fn source_with(operation: &str, member: &str, provision: bool, rule: &str) -> String {
    let provider = if provision {
        format!(
            "namespace anthill.prelude.Int64\n import test.dxvk.Marker\n provides Marker[T = Int64]\n{member}end\n"
        )
    } else {
        String::new()
    };
    format!("namespace test.dxvk\n import anthill.prelude.{{Int64, Bool}}\n sort Marker\n  sort T = ?\n{operation} end\n fact src(1)\n fact src(true)\n {rule}\nend\n{provider}")
}

#[test]
fn operation_free_spec_requirement_executes_with_and_without_a_provider() {
    for provision in [false, true] {
        let mut kb = load_kb_with(&source(
            provision,
            "rule keep[A](?x: A) :- src(?x), Marker[A], anthill.reflect.SortDomain[A]",
        ));
        // A query is typed where it is read (073 §6.2): one leaving `A` open is refused, and
        // one at a value passes the guard that value's dictionary or is refused for none.
        crate::common::assert_refused_naming(
            &crate::common::query_pattern_refusals(&mut kb, "test.dxvk.keep(?x)"),
            &["`Marker` at `keep`'s `A`"],
            "a query leaving `A` open",
        );
        let refused = |kb: &mut KnowledgeBase, pattern: &str| {
            crate::common::assert_refused_naming(
                &crate::common::query_pattern_refusals(kb, pattern),
                &["Marker"],
                pattern,
            )
        };
        if provision {
            assert_eq!(crate::common::pattern_hits(&mut kb, "test.dxvk.keep(1)"), 1);
            refused(&mut kb, "test.dxvk.keep(true)");
        } else {
            refused(&mut kb, "test.dxvk.keep(1)");
        }
    }
}

/// The kernel's type test, `anthill.kernel.domain`, is not written in a query, and a host that
/// builds the goal is held to it as the query's text is (077 S3b step 2, user 2026-12-10): the
/// goal is refused where the query is typed, and the refusal names the `check` to write where one
/// loads. At the spec `Marker` none does. Written bare, `Marker` leaves its parameter `T`
/// unwritten; written `Marker[T = Int64]`, it has no `SortDomain`. 8DXVK's subject, a spec over
/// its parameter not answered by its provisions, is the typed column's now: `?x: Marker` is
/// refused at load, naming the requirement to write instead.
///
/// FAILS with the refusal backed out (`refuse_written_type_test` returns `false`): each goal
/// types, and the resolver's own diagnostic answers it. The `SortDomain` half of the text fails
/// with `written_test_type` naming a `check` at every type with no variable.
#[test]
fn query_domain_is_refused_and_a_spec_column_too() {
    use anthill_core::kb::resolve::ResolveConfig;
    use anthill_core::kb::term::{Literal, Term, Var};
    use smallvec::smallvec;
    let mut kb = load_kb_with(&source_with(
        "  operation tag(x: T) -> Int64\n",
        " operation tag(x: Int64) -> Int64 = 1\n",
        true,
        "",
    ));
    let domain = kb.try_resolve_symbol("anthill.kernel.domain").unwrap();
    let negation = kb.try_resolve_symbol("anthill.kernel.not").unwrap();
    let marker = kb.try_resolve_symbol("test.dxvk.Marker").unwrap();
    let int_sort = kb.try_resolve_symbol("anthill.prelude.Int64").unwrap();
    let t = kb.intern("T");
    let bare = kb.make_sort_ref(marker);
    let int_bound = kb.make_sort_ref(int_sort);
    let at_int = kb.alloc(Term::Fn {
        functor: marker,
        pos_args: smallvec![],
        named_args: smallvec![(t, int_bound)],
    });
    let integer = kb.alloc(Term::Const(Literal::Int(1)));
    let boolean = kb.alloc(Term::Const(Literal::Bool(true)));
    let name = kb.intern("x");
    let vid = kb.fresh_var(name);
    let variable = kb.alloc(Term::Var(Var::Global(vid)));
    for (value, bound, negate, why) in [
        (integer, bare, false, "at `Marker`, which leaves its parameter `T` unwritten"),
        (variable, bare, false, "at `Marker`, which leaves its parameter `T` unwritten"),
        (boolean, bare, true, "at `Marker`, which leaves its parameter `T` unwritten"),
        (integer, at_int, false, "has no `SortDomain`, so no `check` tests it"),
    ] {
        let membership = kb.alloc(Term::Fn {
            functor: domain,
            pos_args: smallvec![value, bound],
            named_args: smallvec![],
        });
        let goal = if negate {
            kb.alloc(Term::Fn {
                functor: negation,
                pos_args: smallvec![membership],
                named_args: smallvec![],
            })
        } else {
            membership
        };
        let refused = kb
            .resolve_with_stats(&[goal], &ResolveConfig::default())
            .expect_err("a host-built `domain` goal is refused where the query is typed");
        assert!(
            refused.refusals().iter().any(|r| r.contains(
                "got `anthill.kernel.domain`, the kernel's own test, which a program does not write"
            ) && r.contains(why)),
            "{why}: {:?}",
            refused.refusals()
        );
    }
    // The query's text is refused the same way.
    crate::common::assert_refused_naming(
        &crate::common::query_pattern_refusals(&mut kb, "anthill.kernel.domain(1, test.dxvk.Marker)"),
        &["`anthill.kernel.domain`", "leaves its parameter `T` unwritten"],
        "the written query",
    );
    // CONTROL: the test a program writes holds of an `Int64`, definite.
    let goal = crate::common::query_pattern_term(
        &mut kb,
        "anthill.reflect.SortDomain[T = anthill.prelude.Int64].check(1)",
    );
    let (answers, stats) = kb.resolve_typed_with_stats(&goal, &ResolveConfig::default());
    assert_eq!(answers.len(), 1);
    assert!(answers[0].is_definite() && stats.errors.is_empty(), "{:?}", stats.errors);
    // The spec as a column's type: refused at load, naming what to write.
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&source_with(
            "  operation tag(x: T) -> Int64\n",
            " operation tag(x: Int64) -> Int64 = 1\n",
            true,
            "rule viaM(?x: Marker) :- src(?x)",
        )),
        &["a spec over its parameter `T`", "`test.dxvk.Marker.T`"],
        "`?x: Marker` at the spec",
    );
}

fn tagger(rule: &str) -> String {
    format!(
        r#"namespace test.dxvkTag
 import anthill.prelude.{{Int64, Bool}}
 sort Tagger
  sort C = ?
  sort Out = ?
  operation tag(x: C) -> Out
  operation code() -> Int64
 end
 sort IntTagger = Tagger[Out = Int64]
 sort Red
  entity red
  provides Tagger[C = Red, Out = Int64]
  operation tag(x: Red) -> Int64 = 7
  operation code() -> Int64 = 7
 end
 sort Blue
  entity blue
  provides Tagger[C = Blue, Out = Bool]
  operation tag(x: Blue) -> Bool = true
  operation code() -> Int64 = 9
 end
 fact src(red(), 10)
 fact src(blue(), 20)
 {rule}
end"#
    )
}

#[test]
fn named_positional_and_aliased_guards_preserve_the_written_instance() {
    for guard in [
        "Tagger[C = A, Out = Int64]",
        "Tagger[A, Int64]",
        "IntTagger[A]",
    ] {
        let keep = format!("rule keep[A](?x: A, ?y) :- src(?x, ?y), {guard}, anthill.reflect.SortDomain[A]");
        answer_is_refused(&keep);
        let mut kb = load_kb_with(&tagger(&keep));
        assert_eq!(pattern_last_ints(&mut kb, "test.dxvkTag.keep(test.dxvkTag.Red.red(), ?y)"), [10], "{guard}");
        // The written `Out = Int64` is kept: `Blue`'s `Out` is `Bool`.
        refused_at(&mut kb, "test.dxvkTag.Blue.blue()");
    }
    let mut kb = load_kb_with(&tagger("rule keep[A](?x: A, ?y) :- src(?x, ?y), Tagger[A], anthill.reflect.SortDomain[A]"));
    assert_eq!(pattern_last_ints(&mut kb, "test.dxvkTag.keep(test.dxvkTag.Red.red(), ?y)"), [10]);
    assert_eq!(
        pattern_last_ints(&mut kb, "test.dxvkTag.keep(test.dxvkTag.Blue.blue(), ?y)"),
        [20],
        "the partial guard admits both providers"
    );
}

#[test]
fn a_partially_applied_alias_member_retains_its_instance() {
    for annotation in ["?x: IntTagger.C", "x: IntTagger.C"] {
        // The body reads no `src`: the column names no type parameter, so the rule can write no
        // `SortDomain` to test a value of `src` there (077.1 stage 3).
        let keep = format!("rule keep({annotation}, ?y) :- ?y <=> 10");
        answer_is_refused(&keep);
        let mut kb = load_kb_with(&tagger(&keep));
        assert_eq!(
            pattern_last_ints(&mut kb, "test.dxvkTag.keep(test.dxvkTag.Red.red(), ?y)"),
            [10],
            "{annotation}"
        );
        refused_at(&mut kb, "test.dxvkTag.Blue.blue()");
    }
}

/// The written instance answers a carrier-less call (`Tagger.code()`) made through the
/// requirement's name, `require t: Tagger[C = A, Out = Int64], t.code(?r)`: only its written
/// `Out = Int64` selects `Red`'s `7`, and with `Out` left open both providers answer. An
/// unnamed guard is refused before such a call, as an operation's `requires` line is before
/// `Tagger.code()` — the requirement supplies the evidence for an instance a call names and
/// does not say which instance that is — and the refusal names the call through a name.
/// (The clause read the dictionary as `?d = require[Tagger[Out = Int64]]` beside the guard,
/// which proposal 060.1 §5 removed.)
#[test]
fn the_written_instance_is_consumed_through_the_existing_dictionary_channel() {
    for guard in [
        "Tagger[C = A, Out = Int64]",
        "Tagger[A, Int64]",
        "IntTagger[A]",
    ] {
        let keep = format!("rule keep[A](?x: A, ?r) :- src(?x, ?), require t: {guard}, t.code(?r), anthill.reflect.SortDomain[A]");
        answer_is_refused(&keep);
        let mut kb = load_kb_with(&tagger(&keep));
        assert_eq!(pattern_last_ints(&mut kb, "test.dxvkTag.keep(test.dxvkTag.Red.red(), ?y)"), [7], "{guard}");
        refused_at(&mut kb, "test.dxvkTag.Blue.blue()");
    }
    let mut kb = load_kb_with(&tagger(
        "rule keep[A](?x: A, ?r) :- src(?x, ?), require t: Tagger[C = A], t.code(?r), anthill.reflect.SortDomain[A]",
    ));
    // `Out` left open: both providers.
    assert_eq!(pattern_last_ints(&mut kb, "test.dxvkTag.keep(test.dxvkTag.Red.red(), ?y)"), [7]);
    assert_eq!(pattern_last_ints(&mut kb, "test.dxvkTag.keep(test.dxvkTag.Blue.blue(), ?y)"), [9]);
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&tagger(
            "rule keep[A](?x: A, ?r) :- src(?x, ?), Tagger[C = A, Out = Int64], Tagger.code(?r), anthill.reflect.SortDomain[A]",
        )),
        &["`Tagger[C = …].code(…)`", "`require s: Tagger[…]`", "`s.code(…)`"],
        "an unnamed guard before a call that writes no instance",
    );
}

#[test]
fn applying_an_introduced_bound_keeps_the_guards_other_bindings() {
    for (carrier, expected) in [("Red", None), ("Blue", Some(20))] {
        for sigil in [true, false] {
            let annotation = if sigil {
                format!("?x: A[C = {carrier}]")
            } else {
                format!("x: A[C = {carrier}]")
            };
            let keep = format!(
                "rule keep[A]({annotation}, ?r) :- ?r <=> 20, Tagger[C = A, Out = Bool]"
            );
            answer_is_refused(&keep);
            let mut kb = load_kb_with(&tagger(&keep));
            let value = format!("test.dxvkTag.{carrier}.{}()", carrier.to_lowercase());
            match expected {
                Some(expected) => assert_eq!(
                    pattern_last_ints(&mut kb, &format!("test.dxvkTag.keep({value}, ?y)")),
                    [expected]
                ),
                // The Red provider's Out is Int64, not Bool.
                None => refused_at(&mut kb, &value),
            }
        }
    }
}

#[test]
fn invalid_guard_bindings_are_load_errors() {
    for guard in [
        "IntTagger[C = A, Out = Bool]",
        "Tagger[C = A, Unknown = Int64]",
        "Tagger[A, Int64, Bool]",
        "Tagger[C = Int64, Out = A]",
    ] {
        let src = tagger(&format!("rule keep[A](?x: A, ?r) :- src(?x, ?r), {guard}"));
        assert!(
            crate::common::try_load_kb_with(&src).is_err(),
            "{guard} must be refused"
        );
    }
}

/// WI-20261113-2KSAA (proposal 074 §2, decided with the user 2026-11-14) — an operation-free
/// abstract sort has values of its own, its providers': a typed column at `Marker` holds `1` by
/// `Int64`'s provision, and a `Bool` is no `Marker`. It was asked with the kernel's `domain(1,
/// Marker)`, which a query no longer writes (077 S3b step 2). Since 077 S3b step 6b++ `Marker`
/// is checked only at load, a sort with no constructors on which no operation is declared: the
/// column runs no test, and the typer takes `1` there by `Int64`'s provision and refuses `true`. A
/// value read from `src`, which holds `1` and `true`, is refused at load: no test at run time
/// would tell them apart, where the column's run-time test answered `1` alone until 6b++. Without
/// the provision nothing is a `Marker` (the control): `1` is refused there.
///
/// FAILS under 6b++'s [TT] and [TO] (`wi_v69ps_s3b6pp_typer_only_test`; `true` loads, and the
/// value read from `src`). Passes its [TP] and [TF] (measured 2026-12-15): at the bare `Marker`,
/// its `T` unwritten, `1` is taken by the provision without the branch [TP] backs out (that
/// branch is `wi_v69ps_s3b6b`'s provided-marker row's, at a written bracket); and the value from
/// `src` meets the head's bound directly, which no flow judge reads. Under 6b's [B] and [R] (the
/// bare `Marker` building a dictionary) the row failed as it stood then.
#[test]
fn query_domain_answers_an_operation_free_sort_by_provision() {
    let mut kb = load_kb_with(&source(true, "rule viaM(?x: Marker) :- ?x <=> 1"));
    assert_eq!(pattern_last_ints(&mut kb, "test.dxvk.viaM(?x)"), [1]);
    for (provision, rule, words) in [
        (true, "rule viaB(?x: Marker) :- ?x <=> true", vec!["expected Marker, got Bool"]),
        (
            true,
            "rule viaM(?x: Marker) :- src(?x)",
            vec![
                "expected Marker, got a value of some type",
                "`Marker` is checked only at load: when the program runs, no test reads a value there",
            ],
        ),
        (false, "rule viaM(?x: Marker) :- ?x <=> 1", vec!["expected Marker, got Int64"]),
    ] {
        crate::common::assert_refused_naming(
            &crate::common::load_errors_of(&source(provision, rule)),
            &words,
            &format!("{rule} (provision: {provision})"),
        );
    }
    let mut kb = load_kb_with(&source(false, ""));
    crate::common::assert_refused_naming(
        &crate::common::query_pattern_refusals(&mut kb, "anthill.kernel.domain(1, test.dxvk.Marker)"),
        &["`anthill.kernel.domain`", "leaves its parameter `T` unwritten"],
        "the kernel's test, written",
    );
}
