//! WI-20260911-5G28A S3a — A TYPE VARIABLE'S DOMAIN RIDES THE REQUIREMENT CHANNEL
//! (`docs/design/060-implementation.md` §7.3, S3; `060-typedomains-implementation.md`).
//!
//! `rule el(?x: T) :- true` inside `sort Wrap[T]` has a bound no term can name: `T` is the
//! instance its CITATION means, and inside `countAt[X]` that instance is a rigid `X` known
//! only to `countAt`'s caller. So the typed-head sweep gives such a bound an IMPLICIT
//! PARAMETER instead of a member goal — since WI-20260925-SHED7 `apply_domain(?d, ?x, T),
//! find_dictionary(SortDomain, SortDomain, ?x, out: ?d)` — and a citation fills it from the caller's own
//! `requires SortDomain[T = X]` slot (§7.3 S2's channel). `apply_domain` runs the domain the
//! dictionary names: its provider's `domain` relation, `Colour.domain` here. The spec is
//! `anthill.reflect.SortDomain`; its instances are DERIVED per sort with a domain
//! (`kb::sort_domain_derive`), and only on demand.
//!
//! What a bound that NAMES its sort does is unchanged in answers: it calls that sort's
//! `domain` directly, the provider being written in the bound.
//!
//! BACK-OUT, measured one axis at a time over the whole `wi_tests` binary (each run, not
//! predicted) — see the rows' own notes for which axis each one answers to:
//!  * [A] `step_init`'s `apply_domain` lowering (the goal left to the builtin, which
//!    delays). 2 red: `a_type_variable_bound_enumerates_the_domain_its_caller_holds` and
//!    `a_bound_value_is_read_through_its_carried_type` — `apply_domain` never runs, so
//!    neither the enumeration nor the membership check decides.
//!  * [V] the sweep's type-variable branch (no implicit read, no `apply_domain`).
//!    1 red: the enumeration row, which flounders as it did before S3. The mode-(in) row
//!    passes — with no member goal the conformance goal alone accepts `red()`.
//!  * [D] §7.3 S3(d), the enclosing sort's parameter per activation
//!    (`bound_var_joins_frame` answering as before). 3 red: both rows above and
//!    `wi_5g28a_citation_bracket_test::a_bound_value_pins_the_parameter_per_activation` —
//!    the shared `T` cannot be pinned, so the conformance goal suspends.
//!  * [G] (RETIRED by WI-20260925-SHED7) the derivation gate's type-variable arm. A
//!    `SortDomain` read is now built from a type — at run time by the resolver, at a
//!    citation by the typer — and never from a provision row, so the arm is gone. The
//!    narrower gate went with proposal 077 S3.1, when every sort with a domain got its rows,
//!    and the rows went with 077 S3b's `SortDomain` step: a domain is made at the call
//!    (`every_sort_with_a_domain_has_one_made_at_the_call`).
//!  * [S] (RETIRED by WI-20260925-SHED7) the ground bound's static `S.domain(?x)`, which
//!    backed out to `domain_member(?x, S)` — a relation SHED7 deleted, so there is nothing
//!    left to back out to: `S.domain` IS the sort's derived `fill` now, not a call into
//!    `domain_member`. SHED7's own axes are in `wi_shed7_fillable_test`.
//!
//! Nothing else in `wi_tests` moved under any axis.

use anthill_core::eval::Value;

/// `Colour` has three values and `Letter` two, so a count cannot be satisfied by the other
/// instance's domain.
const PROGRAM: &str = r#"
namespace wi5g28a.s3
  import anthill.prelude.{Int64, Error, EmptyStream}
  import anthill.reflect.SortDomain

  sort Colour
    entity red
    entity green
    entity blue
  end

  sort Letter
    entity a
    entity b
  end

  -- `el`'s bound is `Wrap`'s own parameter: a TYPE VARIABLE, which no term names
  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
  end

  sort Driver
    operation countAt[X]() -> Int64 effects {Error} requires SortDomain[T = X] =
      Wrap[T = X].el.takeN(5).length()
    operation colours() -> Int64 effects {Error} = countAt[X = Colour]()
    operation letters() -> Int64 effects {Error} = countAt[X = Letter]()
  end
end
"#;

fn drive(entry: &str) -> i64 {
    let mut interp = crate::common::interp_for(PROGRAM);
    match interp.call(&format!("wi5g28a.s3.Driver.{entry}"), &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Int(n)) => n,
        other => panic!("{entry}: expected an Int64, got {other:?}"),
    }
}

/// THE CASE — §7.3 S3's RIGID row. `countAt[X]` holds `SortDomain[T = X]` for its rigid
/// `X`; the citation `Wrap[T = X].el` routes `el`'s implicit read to that slot; the clause
/// runs `apply_domain` on it, which enumerates `X`'s domain. Two instances, two counts, so
/// a fill with the wrong instance cannot pass. Before S3 the citation floundered: `el`'s
/// bound had only the conformance goal, which cannot generate.
#[test]
fn a_type_variable_bound_enumerates_the_domain_its_caller_holds() {
    assert_eq!(drive("colours"), 3, "`Colour`'s three values, through the caller's dictionary");
    assert_eq!(drive("letters"), 2, "and `Letter`'s two, through the other instance's");
}

/// A program that CITES nothing and WRITES no `SortDomain`: `el` is reached from a rule
/// body, so no caller hands it a dictionary.
fn uncited(extra: &str) -> String {
    format!(
        "namespace wi5g28a.s3u\n\
         \x20 sort Colour\n\
         \x20   entity red\n\
         \x20   entity green\n\
         \x20   entity blue\n\
         \x20 end\n\
         \x20 sort Wrap[T]\n\
         \x20   entity wrap(v: T)\n\
         \x20   rule el(?x: T) :- true\n\
         \x20 end\n\
         {extra}\
         end\n"
    )
}

/// MODE (in) NEEDS NO CALLER: with `?x` bound, the implicit read DERIVES the dictionary
/// from the value's carried type, as any anchored `require` does, and `apply_domain` checks
/// membership through it. That derivation makes `Colour`'s `SortDomain` from its domain, which
/// this program never asks for by name — every sort with a domain has one, made at the call (077
/// S3b, the `SortDomain` step).
#[test]
fn a_bound_value_is_read_through_its_carried_type() {
    let mut kb =
        crate::common::load_kb_with(&uncited("  rule inEl(1) :- Wrap.el(red())\n"));
    let answers = crate::common::definite_unary(&mut kb, "wi5g28a.s3u.inEl");
    let ints: Vec<Option<i64>> = answers.iter().map(|v| crate::common::scalar_int(&kb, v)).collect();
    assert!(
        ints == [Some(1)],
        "`red()` is read as a `Colour` and checked against `Colour`'s domain: one definite \
         row, got {answers:?}",
    );
}

/// A FREE TYPE VARIABLE WITH NO CALLER IS REFUSED AT LOAD (077 S3.5d; question 6 (a) of the
/// design doc, decided 2026-12-07). `anyEl(?x) :- Wrap.el(?x)` cites `el` at the type of its own
/// untyped column, and no citation of `anyEl` can say which: an untyped column states no
/// requirement (kernel-language §8.1). Until S3.5d it loaded, and floundered when it ran —
/// undecided rows only. The repair the refusal names, the column's type written in the head
/// (`anyEl[A](?x: A)`), is passed `A`'s domain at each citation: `anyEl[A = Colour](?x)` answers
/// the three colours, definite. FAILS with S3.5d's rule-body refusal backed out: `anyEl` loads.
#[test]
fn a_free_type_variable_with_no_caller_is_refused() {
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&uncited("  rule anyEl(?x) :- Wrap.el(?x)\n")),
        &[
            "`anyEl` cites `wi5g28a.s3u.Wrap.el` at the type of its column `?x`, which it leaves open",
            "write the type of `?x` in `anyEl`'s head",
        ],
        "no domain and no caller",
    );
    let mut kb = crate::common::load_kb_with(&uncited(
        "  rule anyEl[A](?x: A) :- Wrap.el(?x)\n  rule colours(?x) :- anyEl[A = Colour](?x)\n",
    ));
    assert_eq!(
        crate::common::definite_unary(&mut kb, "wi5g28a.s3u.colours").len(),
        3,
        "the repair, cited at `Colour`",
    );
}

/// CONTROL — a bound that NAMES its sort. The sweep calls `Colour.domain(?x)` — the member
/// of `Colour`'s `SortDomain`, dispatched statically because the bound names the provider;
/// it called the retired `domain_member(?x, Colour)` before SHED7, and the three rows are the
/// same. FAILS with the ground bound's FILL backed out (`install_typed_head_domain_goals`'
/// static arm answering `None`, conformance alone): the free `?x` only waits — and sixteen
/// rows of `wi743`, `wi_shed7` and `wi_wt8wg` fail with it. Passes, BY DESIGN, with the bound
/// routed through `apply_domain(Colour, ?x)` instead of the static call: both reach
/// `Colour`'s `fill`, and the static call is the cheaper spelling of one answer, not another
/// answer (both measured, WI-20260925-YNCY3).
#[test]
fn a_bound_that_names_its_sort_enumerates_as_before() {
    let mut kb = crate::common::load_kb_with(&uncited("  rule pick(?x: Colour) :- true\n"));
    assert_eq!(crate::common::definite_unary(&mut kb, "wi5g28a.s3u.pick").len(), 3);
}

/// EVERY SORT WITH A DOMAIN HAS ONE, MADE AT THE CALL (077 S3b, the `SortDomain` step; decided with
/// the user 2026-12-16, "One domain per sort"). From 077 S3.1 every sort with a domain stored a
/// `SortDomain` row and a `Fillable` row beside it, whatever the program asked (§5.3, decided
/// 2026-12-02: eagerly), about 5% of a load (077 S1 (a)). Before that, a demand gate stored none
/// until a written requirement named one, and a rule's guard was refused, "no impl provides
/// `SortDomain`". Now no row of either is stored: the provider search makes a sort's domain where a
/// goal asks for it (`synth::sort_domain_instance`). The last program asks `Colour`'s and
/// `Wrap[T = Colour]`'s through a rule body, and each answers its values; no program stores a row.
/// The rows' absence FAILS with them stored again (a temporary switch of the step,
/// `ANTHILL_SD_STORED=1`, MEASURED); the answers pass either way, by design — both ways answer
/// them.
#[test]
fn every_sort_with_a_domain_has_one_made_at_the_call() {
    let named = "namespace wi5g28a.s3g\n\
         \x20 sort Colour\n\
         \x20   entity red\n\
         \x20 end\n\
         \x20 rule pick(?x: Colour) :- true\n\
         end\n";
    let asked = "namespace wi5g28a.s3m\n\
         \x20 import anthill.reflect.SortDomain\n\
         \x20 sort Colour\n\
         \x20   entity red\n\
         \x20   entity green\n\
         \x20   entity blue\n\
         \x20 end\n\
         \x20 sort Wrap[T]\n\
         \x20   entity wrap(v: T)\n\
         \x20 end\n\
         \x20 rule colours(?x) :- SortDomain[T = Colour].fill(?x)\n\
         \x20 rule wraps(?w) :- SortDomain[T = Wrap[T = Colour]].fill(?w)\n\
         end\n";
    let mut stored: Vec<String> = Vec::new();
    for (src, carriers) in [
        (named.to_string(), vec!["wi5g28a.s3g.Colour"]),
        (uncited(""), vec!["wi5g28a.s3u.Colour", "wi5g28a.s3u.Wrap"]),
        (PROGRAM.to_string(), vec!["wi5g28a.s3.Colour", "wi5g28a.s3.Wrap"]),
        (asked.to_string(), vec!["wi5g28a.s3m.Colour", "wi5g28a.s3m.Wrap"]),
    ] {
        let rows = crate::common::sort_provisions_all(&crate::common::load_kb_with(&src));
        for spec in ["anthill.reflect.SortDomain", "anthill.reflect.Fillable"] {
            for carrier in &carriers {
                if rows.iter().any(|(c, s)| c == carrier && s == spec) {
                    stored.push(format!("{carrier} | {spec}"));
                }
            }
        }
    }
    assert_eq!(stored, Vec::<String>::new(), "no sort's domain is a stored row");
    let mut kb = crate::common::load_kb_with(asked);
    assert_eq!(crate::common::definite_unary(&mut kb, "wi5g28a.s3m.colours").len(), 3, "`Colour`'s three values");
    assert_eq!(
        crate::common::definite_unary(&mut kb, "wi5g28a.s3m.wraps").len(),
        3,
        "`Wrap[T = Colour]`'s three values, `Colour`'s domain held beneath it",
    );
}
