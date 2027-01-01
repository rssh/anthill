//! 077 S3b (WI-20261127-V69PS) — THE OLD DOMAIN SPELLINGS ARE GONE (user, 2026-12-18: "we can not
//! bother. Just delete all special handling of domain"). A sort's domain is derived from its
//! constructors or written in a `SortDomain` block, and it is read through `SortDomain[T]`'s members
//! and a typed column. Two spellings that read or wrote it otherwise are removed:
//!
//!  * the derived VALUE FACE `<Sort>.domain` (`Colour.domain.takeN(5)`, `List[T = Colour].domain`,
//!    the goal `Colour.domain(?x)`). The name is no longer minted, so it names nothing, and a
//!    citation or a goal of it is refused at load as any unknown name is. A domain wanted as a
//!    value is a typed rule cited by name (`rule colours(?x: Colour) :- true`).
//!  * a sort's own `rule domain(?x)`, which REPLACED the sort's derived domain. It is an ordinary
//!    rule of the sort now, and the sort's domain is its constructors'.
//!
//! An infinite primitive's `fill` was the face's name (`Int64.domain`). It is the internal
//! `<P>.__fill` now, as every derived sort's is (`wi_5tk6b_bool_domain_test` has its row).
//!
//! WHICH ROWS FAIL WHEN THE CHANGE IS BACKED OUT — MEASURED with the same programs through the
//! CLI, on the build before the step and on the build after it
//! (`docs/measurements/077-s3b/old-domain/run.sh`; `before.txt` and `after.txt` there):
//!  * `the_value_face_names_nothing` — before, the program loaded, the two citations answered 3
//!    and 5, and the goal answered `red`, `green`, `blue`.
//!  * `a_rule_named_domain_is_an_ordinary_rule` — before, `Hue`'s domain was its `rule domain`:
//!    `colH` and `SortDomainFill[Hue].fill` answered `hr` alone.
//!
//! Passing either way, by design: the controls (`colours` counts 3; `Hue.domain` answers `hr`),
//! and `a_second_load_does_not_double_the_domain`, a guard kept from the value face's tests
//! (`derive_sort_domains` skips a sort that has a domain).

use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::KnowledgeBase;

use crate::common::{interp_for, try_load_kb_with};

fn definite_answers(kb: &mut KnowledgeBase, pattern: &str) -> usize {
    let goal = crate::common::query_pattern_term(kb, pattern);
    kb.resolve_typed(&goal, &ResolveConfig::default())
        .iter()
        .filter(|s| s.is_definite())
        .count()
}

/// The op returns an `Int64`, so the row is a COUNT.
fn int_op(src: &str, qn: &str) -> i64 {
    let mut interp = interp_for(src);
    let v = interp
        .call(qn, &anthill_core::eval::HostValue::all(&[]))
        .map(|h| h.value)
        .unwrap_or_else(|e| panic!("`{qn}` must run: {e:?}"));
    crate::common::scalar_int(interp.kb(), &v).unwrap_or_else(|| panic!("`{qn}` must answer an Int64"))
}

/// The program `docs/measurements/077-s3b/old-domain/face.anthill` measures.
const FACE: &str = r#"
namespace s3b.olddomain.face
  import anthill.prelude.{Int64, Error, List}
  sort Colour
    entity red
    entity green
    entity blue
  end
  sort Driver
    operation viaFace() -> Int64 effects {Error} = Colour.domain.takeN(5).length()
    operation viaList() -> Int64 effects {Error} = List[T = Colour].domain.takeN(5).length()
  end
  rule viaGoal(?x) :- Colour.domain(?x)
end
"#;

/// `<Sort>.domain` NAMES NOTHING: each of the three uses is refused at load, at its own place.
/// CONTROL: the domain as a value is a typed rule cited by name, and it counts three colours.
#[test]
fn the_value_face_names_nothing() {
    let errors = crate::common::load_errors_of(FACE);
    let refused = |at: &str, says: &[&str]| {
        errors
            .iter()
            .any(|e| e.starts_with(at) && says.iter().all(|s| e.contains(s)))
    };
    assert!(
        errors.len() == 3
            && refused("10:52: ", &["Colour.domain.takeN", "unknown functor"])
            && refused("11:52: ", &["List.domain", "unknown functor"])
            && refused("13:23: ", &["Colour.domain` names nothing"]),
        "each use of `.domain` refused at its place, got {errors:#?}"
    );
    let control = FACE
        .replace(
            "    operation viaFace() -> Int64 effects {Error} = Colour.domain.takeN(5).length()\n",
            "    operation viaRule() -> Int64 effects {Error} = colours.takeN(5).length()\n",
        )
        .replace(
            "    operation viaList() -> Int64 effects {Error} = List[T = Colour].domain.takeN(5).length()\n",
            "",
        )
        .replace("  rule viaGoal(?x) :- Colour.domain(?x)\n", "  rule colours(?x: Colour) :- true\n");
    assert_eq!(
        int_op(&control, "s3b.olddomain.face.Driver.viaRule"),
        3,
        "CONTROL: a typed rule cited by name holds every colour"
    );
}

/// The program `docs/measurements/077-s3b/old-domain/body.anthill` measures.
const BODY: &str = r#"
namespace s3b.olddomain.body
  import anthill.prelude.{Int64, Error}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Hue
    entity hr
    entity hg
    rule domain(?x) :- ?x <=> hr()
  end
  rule colH(?x: Hue) :- true
  rule viaFill(?x) :- SortDomainFill[Hue].fill(?x)
  rule viaRule(?x) :- Hue.domain(?x)
end
"#;

/// A RULE NAMED `domain` IN A SORT'S BODY IS AN ORDINARY RULE: `Hue`'s domain is its two
/// constructors, through a typed column and through `SortDomainFill[Hue].fill` alike. CONTROL: the rule
/// itself answers what its body says, `hr` alone.
#[test]
fn a_rule_named_domain_is_an_ordinary_rule() {
    let mut kb = try_load_kb_with(BODY).expect("loads");
    assert_eq!(
        definite_answers(&mut kb, "s3b.olddomain.body.colH(?x)"),
        2,
        "a column typed `Hue` holds both constructors"
    );
    assert_eq!(
        definite_answers(&mut kb, "s3b.olddomain.body.viaFill(?x)"),
        2,
        "`SortDomainFill[Hue].fill` is the constructors' domain"
    );
    assert_eq!(
        definite_answers(&mut kb, "s3b.olddomain.body.viaRule(?x)"),
        1,
        "CONTROL: the rule answers `hr`, as its body says"
    );
}

/// A SECOND LOAD OF THE SAME FILE DOES NOT DOUBLE THE DOMAIN: `derive_sort_domains` skips a sort
/// that has one, so `Colour`'s `fill` keeps one clause per constructor, and a typed column loaded
/// later counts three colours, not six. Kept from the value face's tests, where it guarded the
/// face's clause.
#[test]
fn a_second_load_does_not_double_the_domain() {
    use anthill_core::kb::load::{self, NullResolver};

    let sorts = r#"
namespace s3b.olddomain.reload
  sort Colour
    entity red
    entity green
    entity blue
  end
end
"#;
    let mut kb = try_load_kb_with(sorts).expect("first load");
    let parsed = anthill_core::parse::parse(sorts).expect("parse");
    load::load_all(&mut kb, &[&parsed], &NullResolver).expect("second load of the same file");
    let fill = kb
        .try_resolve_symbol("s3b.olddomain.reload.Colour.__fill")
        .expect("`Colour`'s fill is derived");
    assert_eq!(kb.clause_ids_of(fill).len(), 3, "one case per constructor, not one per load");
    let reader = anthill_core::parse::parse(
        "namespace s3b.olddomain.reader\n  import s3b.olddomain.reload.{Colour}\n  rule colH(?x: Colour) :- true\nend\n",
    )
    .expect("parse");
    load::load_all(&mut kb, &[&reader], &NullResolver).expect("the reader loads");
    assert_eq!(
        definite_answers(&mut kb, "s3b.olddomain.reader.colH(?x)"),
        3,
        "three rows, not six"
    );
}

/// A SORT WITH NO DOMAIN SAYS WHY where a `SortDomain` is asked of it. `Hs[T]`'s field holds a
/// `Map`, which provides no `SortDomain`, so the derivation makes `Hs` none and records why. The value face
/// carried that reason (`Hs.domain(?x)` was refused naming the field); with the face removed, the
/// refusal of `SortDomain[Hs[T = Int64]]` says it, where it said only "no impl provides
/// `SortDomain`; declare `provides …`", advice that cannot repair a field.
///
/// FAILS with the arm backed out (`typing::synth::declined_domain_of` answering `None`): the
/// refusal is the generic one. The CONTROL passes either way: the same rule at a sort whose field
/// has a domain loads and answers.
#[test]
fn a_sort_with_no_domain_says_why() {
    let program = |field: &str| {
        format!(
            "namespace s3b.olddomain.why\n  import anthill.prelude.{{Map, Unit, Int64, Bool}}\n  \
             import anthill.reflect.{{SortDomain, SortDomainFill}}\n  sort Hs[T]\n    entity hs(m: {field})\n  end\n  \
             rule s(?x) :- SortDomainFill[Hs[T = Int64]].fill(?x)\n  \
             rule t(?x) :- SortDomain[Hs[T = Int64]].check(?x, [], ?)\nend\n"
        )
    };
    let errs = crate::common::load_errors_of(&program("Map[K = T, V = Unit]"));
    assert!(
        errs.len() == 1
            && errs[0].contains(
                "`s3b.olddomain.why.Hs` provides no `anthill.reflect.SortDomain`: field `m` of constructor \
                 `s3b.olddomain.why.Hs.hs` has a type with no `SortDomain`"
            ),
        "{errs:#?}"
    );
    let mut kb = try_load_kb_with(&program("Bool")).expect("CONTROL: a field with a domain loads");
    assert_eq!(definite_answers(&mut kb, "s3b.olddomain.why.s(?x)"), 2, "CONTROL: `hs(true)`, `hs(false)`");
}
