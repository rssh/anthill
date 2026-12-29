//! WI-20261121-JE2MT — THE DERIVATIONS READ A PROVISION AT ITS CARRIER (stage 1 of
//! `docs/design/spec-carrier-set.md`; filed with the user 2026-11-21, scope decided 2026-11-22).
//!
//! Two readings of which sort a provision is about disagreed for a spec no operation of which
//! receives on its parameter — `Eq`, `SortDomain`, `TypeValue`: the parameter an operation
//! receives on (`provision_carriers_of_spec`, the witness criterion's), which such a spec has
//! none of, so a witness was filed under the WITNESS; and that parameter or the sole one
//! (`provisions_about`). Both are gone. The owner is `typing::sort_carrier`, the spec's
//! type-vars, all of them (decision 4); `typing::ProvisionsOfSpec` files each provision at its
//! carrier, the spec at its bindings (decision 5), and answers "is a provision at the carrier a
//! derivation would add" by the default rows' unification. Its readers: `eq_derive`'s
//! `EqualityProvisions::speak_for` (was `spoken_for`), `equality_signatures`,
//! `equality_reaching_no_eq` and `written_spec_of`; `load::EqProviders::of`; `sort_domain_derive`
//! and `type_value_derive`'s `already`. `LoadError::HandWrittenTypeValue` names the PROVIDER.
//!
//! WHAT MOVED, MEASURED 2026-11-22 on the selected binary (design §5: one verdict, b1):
//! * b1, `a_witness_of_sort_domain_is_its_carriers_domain` — `sort_domain_derive`'s `already`
//!   read by provider again (what the witness criterion answered for `SortDomain`) FAILED it: the
//!   call answered 3, the derived row's `red`, `green`, `blue`, and `Colour` had a derived row
//!   beside `W`'s. Proposal 077 S3.1 (question 5) refuses the witness at load, so no `SortDomain`
//!   provision that loads is at another carrier than its provider's: b1 is
//!   [`a_witness_of_sort_domain_is_refused`] now, and the domain written at `Colour`'s carrier is
//!   [`a_domain_written_at_its_carrier_is_the_one_read`].
//! * [`a_provision_that_leaves_its_type_var_out_is_refused_once`] — a left-out binding read as
//!   `?` (decision 3's reading, which lands with stage 2) FAILS it: one refusal and about 150
//!   equality-closure errors, one per stdlib composite.
//!
//! READERS MOVED WITH NO VERDICT TO MOVE, each on the reading it already had for these specs:
//! `eq_derive`'s four and `EqProviders` read `Eq`'s sole parameter before (TV0PA), and a binding
//! headed by a sort is at that sort's carrier now. `wi_tv0pa_eq_gives_partial_eq_test` drives
//! them, and stays green. `type_value_derive`'s `already` moves only for a refused program (a
//! written `TypeValue` is refused wherever it stands), and `written_spec_of`, which now follows a
//! forwarded row to its source AT THE SAME CARRIER rather than to the provider's first, names
//! the same spec in every program the suite has: no provider writes the equality family at two
//! carriers with no `eq` at either.
//!
//! PASS EITHER WAY BY DESIGN: [`a_sort_no_provision_speaks_for_derives_its_own_domain`] (the
//! derivation where nothing stands) and [`a_written_type_value_is_refused_naming_its_writer`]
//! (b2: the witness criterion still filed `W`'s row under `W`, so the carrier reading and the
//! provider name `W` alike today — the guard for stage 2, WI-20261122-CXR5B, when the criterion
//! moves).

use crate::common::{interp_for, load_errors_of, load_kb_with, sort_provisions};

/// `Colour` with `colour` written in it, a `Wrap` whose `el` fills its element through a
/// `SortDomain` dictionary, a driver counting what `fill` yields at `Colour`, and `decls`.
fn domain_program(ns: &str, colour: &str, decls: &str) -> String {
    format!(
        r#"
namespace {ns}
  import anthill.prelude.{{Int64, Error}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}

  sort Colour
    entity red
    entity green
    entity blue
{colour}
  end

{decls}

  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
  end

  sort Driver
    operation countAt[X]() -> Int64 effects {{Error}} requires SortDomain[T = X] =
      Wrap[T = X].el.takeN(9).length()
    operation colours() -> Int64 effects {{Error}} = countAt[X = Colour]()
  end
end
"#
    )
}

/// What `Driver.colours()` answers.
fn colours(src: &str, ns: &str) -> i64 {
    let mut interp = interp_for(src);
    match interp.call(&format!("{ns}.Driver.colours"), &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Ok(anthill_core::eval::Value::Int(n)) => n,
        other => panic!("`{ns}.Driver.colours` did not answer an Int64: {other:?}"),
    }
}

/// Does `provider` provide `SortDomain` or `SortDomainFill` by a row of its own?
fn provides_sort_domain(src: &str, provider: &str) -> bool {
    sort_provisions(&load_kb_with(src))
        .iter()
        .any(|(p, spec)| p == provider && spec.starts_with("anthill.reflect.SortDomain"))
}

/// b1. `W` writes `Colour`'s domain: refused at load, naming `W` (proposal 077 S3.1, its question
/// 5 — a type's domain is written on its carrier). It loaded before, and since JE2MT a call at
/// `Colour` read it, `red` alone. Read at the parameter an operation receives on — `SortDomain`
/// declares none — `W`'s provision had been filed under `W`, nothing seemed to provide
/// `SortDomain` at `Colour`, and the loader derived it a second row, which answered: three
/// colours, `W`'s domain never read. FAILS with the refusal backed out
/// (`typing::sort_domain_off_its_carrier` answering `None`): the program loads.
#[test]
fn a_witness_of_sort_domain_is_refused() {
    let ns = "wije2mt.witness";
    let src = domain_program(
        ns,
        "",
        "  sort W\n    entity w\n    provides SortDomain[T = Colour]\n    rule domain(?x) :- ?x <=> red()\n  end",
    );
    let errs = load_errors_of(&src);
    assert_eq!(errs.len(), 1, "one refusal: {errs:#?}");
    assert!(
        errs[0].contains(&format!(
            "'{ns}.W' writes `provides anthill.reflect.SortDomain[T = Colour]`, but a `SortDomain` is \
             written only on its carrier"
        )),
        "{errs:#?}"
    );
}

/// b1 at the carrier: `Colour` writes its domain in a block, and a call at `Colour` reads it,
/// `red` alone; one `SortDomainFill` row stands at `Colour`, its own. The control of
/// [`a_witness_of_sort_domain_is_refused`]. The written row is the only one: a domain is made at
/// the call only where the sort writes none (`typing::domain_made_at_the_call`, 077 S3b).
#[test]
fn a_domain_written_at_its_carrier_is_the_one_read() {
    let ns = "wije2mt.carrier";
    let src = domain_program(
        ns,
        "    provides SortDomainFill[T = Colour] where\n      rule fill(red) :- true\n    end",
        "",
    );
    assert_eq!(colours(&src, ns), 1, "`Colour`'s written domain answers: `red` alone");
    let rows = sort_provisions(&load_kb_with(&src))
        .into_iter()
        .filter(|(p, spec)| *p == format!("{ns}.Colour") && spec == "anthill.reflect.SortDomainFill")
        .count();
    assert_eq!(rows, 1, "one `SortDomainFill` row at `Colour`, its own");
}

/// The control: with nothing at `Colour`'s carrier, `Colour` has the domain its constructors make,
/// and the call answers all three. It is made at the call, and no row of it stands (077 S3b, the
/// `SortDomain` step); with the rows stored again (a temporary switch of the step,
/// `ANTHILL_SD_STORED=1`) one stood here, its derived row (MEASURED).
#[test]
fn a_sort_no_provision_speaks_for_has_its_own_domain() {
    let ns = "wije2mt.own";
    let src = domain_program(ns, "", "");
    assert_eq!(colours(&src, ns), 3);
    assert!(!provides_sort_domain(&src, &format!("{ns}.Colour")), "made at the call, stored as no row");
}

/// A provision that leaves its spec's one type-var out is refused (`ProvisionNamesNoCarrier`),
/// and refused ONCE: read as at its provider, as §5.2 says of a left-out carrier parameter, it
/// is about `A` alone. Read as `?`, it was at every carrier, and every composite of the stdlib
/// had its closed equality changed by it.
#[test]
fn a_provision_that_leaves_its_type_var_out_is_refused_once() {
    let src = r#"
namespace wije2mt.leftout
  import anthill.prelude.{PartialEq, Int64}
  sort A
    entity a(v: Int64)
    provides PartialEq
  end
end
"#;
    let errs = load_errors_of(src);
    assert!(errs.iter().any(|e| e.contains("names no carrier")), "{errs:#?}");
    assert!(
        !errs.iter().any(|e| e.contains("is closed, and has changed")),
        "no composite's equality is changed by a provision about `A`: {errs:#?}"
    );
}

/// b2. A written `TypeValue` is refused naming who WROTE it: the witness `W`, not `C`, which
/// wrote nothing.
#[test]
fn a_written_type_value_is_refused_naming_its_writer() {
    let src = r#"
namespace wije2mt.tv
  import anthill.reflect.{TypeValue}
  sort C
    entity c
  end
  sort W
    provides TypeValue[T = C]
  end
end
"#;
    let errs = load_errors_of(src);
    assert!(
        errs.iter().any(|e| e.contains("'wije2mt.tv.W' writes `provides anthill.reflect.TypeValue")),
        "{errs:#?}"
    );
    assert!(!errs.iter().any(|e| e.contains("'wije2mt.tv.C' writes")), "{errs:#?}");
}
