//! 077 S3b, the `SortDomain` step — ONE DOMAIN PER SORT, MADE AT THE CALL (decided with the user
//! 2026-12-16, "One domain per sort").
//!
//! A sort writes its domain for its own type — `provides SortDomain[T = Inside[T = T]] :-
//! SortDomain[T = T]`, or `Inside[T]` — or writes none, and has the one its constructors make. A
//! domain written for one type of the sort only (`SortDomain[T = Inside[T = Colour]]`) is refused
//! at load (`DomainOffItsCarrier::OneTypeOnly`): the sort's other types would have none. MEASURED
//! at 9637f3be6, where it loaded: the typed column ran the one written at every type, so
//! `rule colIB(?x: Inside[T = Bool])` answered nothing, silently, where the search refused
//! `countAt[X = Inside[T = Bool]]()` at load.
//!
//! A domain the sort does not write is MADE AT THE CALL (`typing::domain_made_at_the_call`,
//! `synth::sort_domain_instance`): the provider search builds the sort's `SortDomain` where a goal
//! asks for it, holding the sort's `requires` and the `SortDomain` of each parameter its domain
//! reads, laid out as the stored row was. No row is stored, where every sort with a domain stored
//! two from 077 S3.1, `SortDomain`'s and `Fillable`'s (about 5% of a load, 077 S1 (a)); `Fillable`
//! was removed since (2026-12-19).
//!
//! ── WHICH TESTS FAIL WHEN EACH PART IS BACKED OUT ──────────────────────────────────
//!
//! MEASURED with temporary switches, since removed, over the 67 test files that use a domain, 910
//! tests, the optimized build:
//!
//! * Nothing made at the call, and no row stored: 224 fail, in 47 files, among them every answer
//!   of [`a_sort_that_writes_no_domain_has_one_made_at_the_call`] and
//!   [`a_domain_written_for_its_own_type_answers_at_every_type`]'s `Colour` and `Bool`, refused at
//!   load ("no impl provides `SortDomain`").
//! * An arrow not read as its `Function` application (`synth::domain_sort_of`): 13 fail, each a
//!   `SortDomain` at a function type that `Function`'s stored row answered —
//!   `wi_v69ps_s3b6b_whole_type_test_test` 3, `wi_v69ps_s3b6pp_check_at_load_test` 4,
//!   `wi_v69ps_s3b6pp_provider_chains_test` 4, `wi_v69ps_s3b6p_implicit_domain_test` 1 and `wi_hwd8a` 1.
//! * The one-type refusal answering nothing for a binding at the sort itself: 2 fail —
//!   [`a_domain_written_for_one_type_of_its_sort_is_refused`] (both programs load) and `wi_hwd8a
//!   …a_written_sort_domain_at_a_tuple_is_refused` (`Inside[T = (Colour, Colour)]` loads).
//! * The made binding not read where no row stands (`typing::made_domain_view`): 1 failed, the
//!   test that stood where [`a_value_of_a_sort_with_a_domain_is_no_sortdomain_value`] stands. It
//!   held that a value of a sort with a domain was taken where a `SortDomain` is expected; such
//!   a value is refused there since 2026-12-28, and this back-out is not measured again.
//! * `SortDomain` not counted as provided where no row stands (`spec_has_any_providers`): none of
//!   the 67 files calls so, and [`a_rule_passes_on_no_sortdomain_it_does_not_declare`] was written
//!   for it: its program loads and answers 1.
//! * The rows stored again (`ANTHILL_SD_STORED=1`, which also makes nothing at the call): 15 fail —
//!   the no-row assertion of [`a_sort_that_writes_no_domain_has_one_made_at_the_call`],
//!   `wi_5g28a …every_sort_with_a_domain_has_one_made_at_the_call`, `wi_je2mt
//!   …a_sort_no_provision_speaks_for_has_its_own_domain`, `wi869
//!   …a_conditional_provisions_goals_answer_a_reflect_query` (16 rows, not 12), and 11 tests that
//!   list a sort's provisions exactly (`wi1000` 1, `wi1098` 7, `wi931` 1, `wi978` 2), which see
//!   the two rows. Every answer is the same either way, and so is every program of
//!   `docs/measurements/077-s3b/sd/`: the rows and the made domain are one provider.
//!
//! Pass either way, by design: [`the_sorts_requires_holds_beneath_its_made_domain`], since the
//! stored row held the sort's `requires` too; a written row answering in place of a made one
//! (`typing::domain_made_at_the_call`'s rows check), since where the row's conditions are the
//! domain's the two are one dictionary; and the layout caches cleared once the domains are
//! recorded (`load_phase_inner`), since no pass lays a domain's dictionary out before.

use anthill_core::eval::{HostValue, Value};

use crate::common::{definite_unary, interp_for, load_errors_of, load_kb_with, sort_provisions_all};

fn int_of(src: &str, entry: &str) -> i64 {
    let mut interp = interp_for(src);
    match interp.call(entry, &HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Int(n)) => n,
        other => panic!("{entry}: expected an Int64, got {other:?}"),
    }
}

const ONE_TYPE: &str = r#"
namespace test.odps.one
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
  end
  sort Inside[T]
    entity inside(v: T)
    provides SortDomainFill[T = Inside[T = Colour]] where
      rule fill(inside(v: red)) :- true
    end
  end
end
"#;

const PAIR_OF_ONE: &str = r#"
namespace test.odps.pair
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Duo[A, B]
    entity duo(a: A, b: B)
    provides SortDomainFill[T = Duo[A = A, B = A]] :- SortDomainFill[T = A] where
      rule fill(duo(a: ?x, b: ?y)) :- SortDomainFill[T = A].fill(?x), SortDomainFill[T = A].fill(?y)
    end
  end
end
"#;

/// A DOMAIN WRITTEN FOR ONE TYPE OF ITS SORT ONLY IS REFUSED: `Inside[T = Colour]`, with one error,
/// which names the sort's own type to write it for; and `Duo[A = A, B = A]`, the pairs whose two
/// parts are of one type, whose own type is `Duo[A = A, B = B]`. Both loaded at 9637f3be6.
#[test]
fn a_domain_written_for_one_type_of_its_sort_is_refused() {
    let errs = load_errors_of(ONE_TYPE);
    assert_eq!(errs.len(), 1, "{errs:#?}");
    for token in [
        "'test.odps.one.Inside' writes `provides anthill.reflect.SortDomainFill[T = Inside[T = Colour]]`, \
         but a sort has one domain, for every type of it",
        "This clause writes it for `Inside[T = Colour]` only, and the sort's other types would have none",
        "Write it for `Inside[T = T]`",
    ] {
        assert!(errs[0].contains(token), "`{token}`: {errs:#?}");
    }
    let errs = load_errors_of(PAIR_OF_ONE);
    assert!(
        errs.iter().any(|e| e.contains("'test.odps.pair.Duo' writes `provides anthill.reflect.SortDomainFill[T = Duo[A = A, B = A]]`")
            && e.contains("Write it for `Duo[A = A, B = B]`")),
        "{errs:#?}"
    );
}

/// `sort Inside[T, U]` whose block of the domain's `spec` stands at `at`, under a condition on `of`;
/// where `spec` is `SortDomain`, beside a `fill` written for the sort's own type.
fn under_a_condition(spec: &str, at: &str, of: &str) -> String {
    let own = "    provides SortDomainFill[Inside[T, U]] :- SortDomainFill[T] where\n      \
               rule fill(inside(?x)) :- SortDomainFill[T].fill(?x)\n    end\n";
    let (beside, rule) = if spec == "SortDomain" { (own, "check") } else { ("", "fill") };
    format!(
        "namespace test.odps.cond\n  import anthill.prelude.{{Bool}}\n  \
         import anthill.reflect.{{SortDomain, SortDomainFill}}\n  sort Inside[T, U]\n    entity inside(v: {of})\n\
         {beside}    provides {spec}[{at}] :- {spec}[{of}] where\n      \
         rule {rule}(inside(?x)) :- {spec}[{of}].{rule}(?x)\n    end\n  end\n  \
         rule all(?x: Inside[Bool, Bool]) :- true\nend\n"
    )
}

/// A DOMAIN WHOSE CONDITION READS A PARAMETER THAT ITS TYPE LEAVES OUT IS REFUSED, with one error:
/// the parameter left out of `Inside` is another variable than `T` (kernel-language §5.3, "A sort
/// has one domain"; decided with the user 2026-12-18). It is refused at the declaration, with no
/// call that needs it: until 2026-12-28 the declaration loaded, and `all(?x)` answered. FAILS with
/// `typing::sort_domain_condition_off_its_type` answering `None`: each program loads.
///
/// Controls, which pass either way: the sort's own type, and a type that leaves out the parameter
/// that no condition reads.
#[test]
fn a_domain_whose_condition_reads_a_parameter_left_out_is_refused() {
    for (spec, at, of) in [
        ("SortDomainFill", "Inside", "T"),
        ("SortDomainFill", "Inside[T = T]", "U"),
        ("SortDomain", "Inside", "T"),
    ] {
        let errs = load_errors_of(&under_a_condition(spec, at, of));
        assert_eq!(errs.len(), 1, "{spec} at {at}: {errs:#?}");
        for token in [
            format!("'test.odps.cond.Inside' writes `provides anthill.reflect.{spec}[T = {at}]`"),
            format!("with a condition that reads `{of}`, but `{at}` leaves `{of}` out"),
            "Write the domain for `Inside[T = T, U = U]`".to_string(),
        ] {
            assert!(errs[0].contains(&token), "`{token}`: {errs:#?}");
        }
    }
    for (at, of) in [("Inside[T, U]", "T"), ("Inside[T = T]", "T"), ("Inside[U = U]", "U")] {
        let mut kb = load_kb_with(&under_a_condition("SortDomainFill", at, of));
        assert_eq!(definite_unary(&mut kb, "test.odps.cond.all").len(), 2, "at {at}");
    }
}

fn own_type(provided: &str) -> String {
    format!(
        r#"
namespace test.odps.own
  import anthill.prelude.{{Int64, Error, Bool}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}
  sort Colour
    entity red
    entity green
  end
  sort Inside[T]
    entity inside(v: T)
    provides SortDomainFill[T = {provided}] :- SortDomainFill[T = T] where
      rule fill(inside(v: ?x)) :- SortDomainFill[T = T].fill(?x)
    end
  end
  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
  end
  sort Driver
    operation countAt[X]() -> Int64 effects {{Error}} requires SortDomain[T = X] =
      Wrap[T = X].el.takeN(9).length()
    operation atColour() -> Int64 effects {{Error}} = countAt[X = Inside[T = Colour]]()
    operation atBool() -> Int64 effects {{Error}} = countAt[X = Inside[T = Bool]]()
  end
  rule colIB(?x: Inside[T = Bool]) :- true
end
"#
    )
}

/// The control of [`a_domain_written_for_one_type_of_its_sort_is_refused`]: A DOMAIN WRITTEN FOR
/// ITS SORT'S OWN TYPE ANSWERS AT EVERY TYPE of it, by either spelling, `Inside[T = T]` and
/// `Inside[T]`: two values at `Colour` and two at `Bool`, through the provider search and through
/// a typed column alike.
#[test]
fn a_domain_written_for_its_own_type_answers_at_every_type() {
    for provided in ["Inside[T = T]", "Inside[T]"] {
        let src = own_type(provided);
        assert_eq!(int_of(&src, "test.odps.own.Driver.atColour"), 2, "{provided}: at `Colour`");
        assert_eq!(int_of(&src, "test.odps.own.Driver.atBool"), 2, "{provided}: at `Bool`");
        let mut kb = load_kb_with(&src);
        assert_eq!(definite_unary(&mut kb, "test.odps.own.colIB").len(), 2, "{provided}: the column");
    }
}

const MADE: &str = r#"
namespace test.odps.made
  import anthill.prelude.{Int64, Error}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
  end
  sort Plain[T]
    entity plain(v: T)
  end
  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
  end
  sort Driver
    operation countAt[X]() -> Int64 effects {Error} requires SortDomain[T = X] =
      Wrap[T = X].el.takeN(9).length()
    operation viaGeneric[Y]() -> Int64 effects {Error} requires SortDomain[T = Y] =
      countAt[X = Plain[T = Y]]()
    operation direct() -> Int64 effects {Error} = countAt[X = Plain[T = Colour]]()
    operation generic() -> Int64 effects {Error} = viaGeneric[Y = Colour]()
    operation sdAt[X](x: X) -> Int64 requires SortDomain[T = X] = 1
    operation sdOf() -> Int64 = sdAt(plain(v: Colour.red))
  end
  rule plains(?x) :- SortDomainFill[T = Plain[T = Colour]].fill(?x)
end
"#;

/// A SORT THAT WRITES NO DOMAIN HAS ONE, MADE AT THE CALL: `Plain[T = Colour]`'s answers two values
/// called directly, through a generic operation that holds `SortDomain[T = Y]`, and through a rule
/// body, and at an operation that reads nothing of it (`sdAt`; it was `fillableAt`, under
/// `requires Fillable[T = X]`, until `Fillable` was removed, 2026-12-19). No row of `SortDomain`
/// is stored for `Plain` or `Colour`.
#[test]
fn a_sort_that_writes_no_domain_has_one_made_at_the_call() {
    assert_eq!(int_of(MADE, "test.odps.made.Driver.direct"), 2, "called directly");
    assert_eq!(int_of(MADE, "test.odps.made.Driver.generic"), 2, "through `viaGeneric[Y = Colour]`");
    assert_eq!(int_of(MADE, "test.odps.made.Driver.sdOf"), 1, "`sdAt` at `Plain[T = Colour]`");
    let mut kb = load_kb_with(MADE);
    assert_eq!(definite_unary(&mut kb, "test.odps.made.plains").len(), 2, "through a rule body");
    let stored: Vec<(String, String)> = sort_provisions_all(&kb)
        .into_iter()
        .filter(|(c, s)| {
            c.starts_with("test.odps.made.")
                && s == "anthill.reflect.SortDomain"
        })
        .collect();
    assert_eq!(stored, Vec::<(String, String)>::new(), "made at the call, stored as no row");
}

const VALUE: &str = r#"
namespace test.odps.value
  import anthill.prelude.{Int64, List}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
  end
  sort Wrap[T]
    entity wrap(v: T)
  end
  sort Holder
    entity holder(d: SortDomain)
  end
  sort D
    operation f(x: SortDomain) -> Int64 = 1
    operation fC(x: SortDomain[T = Colour]) -> Int64 = 2
    operation fW(x: SortDomain[T = Wrap[T = Colour]]) -> Int64 = 3
    operation fWAny(x: SortDomain) -> Int64 = 4
    operation size(h: Holder) -> Int64 = 5
    operation count(xs: List[T = SortDomain]) -> Int64 = 6
    operation viaArg() -> Int64 = f(red)
    operation viaColour() -> Int64 = fC(red)
    operation viaWrap() -> Int64 = fW(wrap(v: red))
    operation viaWrapAny() -> Int64 = fWAny(wrap(v: red))
    operation viaField() -> Int64 = size(holder(d: red))
    operation viaList() -> Int64 = count([red])
  end
  rule r(?x: SortDomain) :- ?x = red
end
"#;

/// A VALUE OF A SORT WITH A DOMAIN IS NO `SortDomain` VALUE (decided with the user 2026-12-27: a
/// rule counts as an operation, so `SortDomain`, whose members are the rules `fill` and `check`,
/// is a sort with a dictionary). A value typed at it is its provider
/// (`rule_is_operation_class_test`'s T1 passes one), and a value of a sort that provides it is
/// refused there, as `3` is at `Additive[T = Int64]`: `red` at `SortDomain`, at `SortDomain[T =
/// Colour]`, in an entity field and in a list; `wrap(v: red)` at `SortDomain[T = Wrap[T =
/// Colour]]` and at `SortDomain`; a result typed `SortDomain`; and the rule head `?x:
/// SortDomain`, refused as a rule variable typed at any spec over a parameter is. Until then
/// each was taken, since `SortDomain` had no dictionary; that a sort with a domain PROVIDES
/// `SortDomain`, its domain made at the call, stands as it did
/// ([`a_sort_that_writes_no_domain_has_one_made_at_the_call`]).
///
/// FAILS with the class reading `operation`s alone (`typing::sort_class`): the program loads, and
/// the result typed `SortDomain` is refused by the return rule, in another sentence.
#[test]
fn a_value_of_a_sort_with_a_domain_is_no_sortdomain_value() {
    const SPEC: &str = "`anthill.reflect.SortDomain` is a spec over its parameter `T`";
    let errs = load_errors_of(VALUE);
    for (position, expected, got) in [
        ("f.x (op-arg)", "SortDomain", "Colour"),
        ("fC.x (op-arg)", "SortDomain[T = Colour]", "Colour"),
        ("fW.x (op-arg)", "SortDomain[T = Wrap[T = Colour]]", "Wrap[T = Colour]"),
        ("fWAny.x (op-arg)", "SortDomain", "Wrap[T = Colour]"),
        ("holder.d (entity-field)", "SortDomain", "Colour"),
    ] {
        let text = format!("type mismatch in {position}: expected {expected}, got {got} — {SPEC}");
        assert!(errs.iter().any(|e| e.contains(&text)), "{position}: {errs:#?}");
    }
    // `SortDomain` leaves its argument out inside the list's type, so the literal has a type of its
    // own first (proposal 077.1 §5).
    let list = "type mismatch in count.xs (op-arg): expected List[T = SortDomain], got List[T = Colour]";
    assert!(errs.iter().any(|e| e.contains(list)), "{errs:#?}");
    assert!(
        errs.iter().any(|e| e.contains("a rule variable is typed `anthill.reflect.SortDomain`, a spec over its parameter `T`")),
        "{errs:#?}"
    );
    assert_eq!(errs.len(), 7, "{errs:#?}");
    let errs = load_errors_of(
        "namespace test.odps.ret\n  import anthill.reflect.{SortDomain, SortDomainFill}\n  sort Colour\n    entity red\n  end\n  \
         sort D\n    operation g() -> SortDomain = red\n  end\nend\n",
    );
    assert_eq!(errs.len(), 1, "{errs:#?}");
    assert!(
        errs[0].contains(&format!("type mismatch in g.return (op-return): expected SortDomain, got Colour — {SPEC}")),
        "{errs:#?}"
    );
}

const CARRIED: &str = r#"
namespace test.odps.carried
  import anthill.prelude.{Int64}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
  end
  sort D
    operation tag[X](x: X) -> Int64 requires SortDomain[T = X] = 1
  end
  rule open(?x, ?n) :- ?n <=> D.tag(?x)
end
"#;

/// A RULE PASSES ON NO `SortDomain` IT DOES NOT DECLARE, the domains made at the call as when they
/// were stored: `open` calls `D.tag` at an `?x` nothing types, so `tag`'s `requires SortDomain[T =
/// X]` is at a type the call does not fix, and the rule declares none: refused at load. Read so
/// because `SortDomain` has providers (`spec_has_any_providers`), which the stored rows said and the
/// made domains say. FAILS with that answer backed out: the program loads, and `open(green, ?n)`
/// answers 1, MEASURED. Its control: a call at a type the clause fixes, `item(?x)` over `fact
/// item(red)`, needs no requirement, and answers 1.
#[test]
fn a_rule_passes_on_no_sortdomain_it_does_not_declare() {
    let errs = load_errors_of(CARRIED);
    assert_eq!(errs.len(), 1, "{errs:#?}");
    assert!(
        errs[0].contains(
            "expected a requirement of `SortDomain` the clause declares, at the type the call of \
             `test.odps.carried.D.tag` is at"
        ),
        "{errs:#?}"
    );
    let fixed = CARRIED.replace(
        "  rule open(?x, ?n) :- ?n <=> D.tag(?x)\n",
        "  fact item(red)\n  rule colourItem(?x: Colour) :- item(?x)\n  rule fixedAt(?n) :- colourItem(?x), ?n <=> D.tag(?x)\n",
    );
    let mut kb = load_kb_with(&fixed);
    assert_eq!(definite_unary(&mut kb, "test.odps.carried.fixedAt").len(), 1, "the control");
}

fn requiring(provider: &str) -> String {
    format!(
        r#"
namespace test.odps.req
  import anthill.prelude.{{Int64, Error}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}
  sort Base2 end
{provider}
  sort Hue
    requires Base2
    entity hr
    entity hg
  end
  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
  end
  sort Driver
    operation countAt[X]() -> Int64 effects {{Error}} requires SortDomain[T = X] =
      Wrap[T = X].el.takeN(9).length()
    operation hues() -> Int64 effects {{Error}} = countAt[X = Hue]()
  end
  rule chkH(?x) :- SortDomain[T = Hue].check(?x, [], ?)
  rule hrIsHue(1) :- SortDomain[T = Hue].check(hr(), [], ?)
end
"#
    )
}

/// THE SORT'S `requires` HOLDS BENEATH ITS MADE DOMAIN, as beneath the row stored before: `Hue
/// requires Base2`, and with nothing providing `Base2` both readers of `Hue`'s domain are refused
/// at load, naming `Base2`. With a provider of it, `countAt[X = Hue]` answers both hues, and
/// `check` holds of `hr`.
#[test]
fn the_sorts_requires_holds_beneath_its_made_domain() {
    // One refusal per reader: `countAt`'s requirement, and each rule's `check`.
    let errs = load_errors_of(&requiring(""));
    assert_eq!(errs.len(), 3, "{errs:#?}");
    assert!(
        errs.iter().any(|e| e.contains("a provision answers it, but `test.odps.req.Base2` beneath it does not hold")),
        "{errs:#?}"
    );
    assert!(errs.iter().any(|e| e.contains("no provider answers `test.odps.req.Base2`")), "{errs:#?}");
    let provided = requiring("  sort BP\n    provides Base2\n  end");
    assert_eq!(int_of(&provided, "test.odps.req.Driver.hues"), 2);
    let mut kb = load_kb_with(&provided);
    assert_eq!(definite_unary(&mut kb, "test.odps.req.hrIsHue").len(), 1, "`check` holds of `hr`");
}
