//! Proposal 073 §2 — A SORT WITH ABSTRACT VALUES THAT PROVIDES A SPEC AT ONE OF ITS OWN
//! PARAMETERS, NOT FOR ITS CARRIERS: `Mid provides Sp2[T = T]`, with `Sp2.name(x: T)` and
//! `Mid.other(m: Self)`. A carrier's instance of `Sp2` is its own provision, at its own `T`:
//! `V provides Sp2[T = Int64]`, which the loader derives from `V provides Mid[T = Int64]`
//! (WI-1109). Two places read a sort with abstract values as answering for its carriers
//! wherever it provides a spec:
//!
//!   * the prediction of a dictionary's layout from its two sorts (`dict_layout`, WI-866)
//!     counted `V`'s derived row as `Mid`'s, and laid `V`'s `Sp2` out as `Mid`'s, one slot,
//!     where the resolver built `Sp2`'s, none. Every program here but the controls panicked at
//!     load: "WI-866: the resolver's sub-goal list for `….Sp2` supplied by `….V` — produced 0
//!     slot(s) … but `dict_layout` predicts 1 slot(s)". Since 3999aab91 (WI-20261105-P0QGF);
//!     found during WI-20261127-V69PS (`docs/design/077-s3b-check-member.md`, "The WI-866
//!     crash, read").
//!   * the resolver answered `Sp2[T = V]` with `V`'s own instance of `Mid`, which is at
//!     `T = Int64`.
//!
//! Both now ask one question, `typing::instances::provides_for_its_carriers`: the spec receives
//! on itself (`FiniteStream provides Stream`), or the provision binds the spec's carrier to the
//! sort (`Mid provides Top[C = Self]`). The programs, measured with the CLI before and after:
//! `docs/measurements/077-s3b/wi866/`.
//!
//! BACK-OUTS, each measured with this file:
//!   * the whole fix: every row but the two controls panics at load, with the message above;
//!   * the prediction's reading of a derived row alone (`spec_reached_through_abstract_provision`
//!     counting every row derived from a sort with abstract values as that sort's): the same;
//!   * the resolver's check alone (`carrier_own_instance_goal`):
//!     `a_dictionary_at_the_carriers_type_is_the_sorts_own` fails at run time, "dispatching
//!     dict for `….Mid.name` has arity 1 but its requires chain wants 0 slot(s)", the
//!     dictionary being `V`'s instance of `Mid` and the prediction `Sp2`'s;
//!   * the member's reader alone (`call_class::provides_spec_itself`): every row passes. It asks
//!     the prediction's question about a derived row, and is kept the same predicate so the
//!     two cannot part; the member it finds through `Mid` is the one `V`'s table holds.
//!
//! CONTROLS, passing in every configuration by design:
//! `a_provision_for_its_carriers_is_still_the_carriers_instance` (`Mid provides Top[C = Self]`)
//! and `a_sort_with_no_abstract_values_answers_the_same` (the witness program without `other`).

use anthill_core::eval::{self, HostValue};

use crate::common::{assert_refused_naming, interp_for, load_errors_of};

/// Each `(op, want)`: the nullary operation `op` of `src` answers the `Int64` `want`, all on one
/// load.
fn assert_ints(src: &str, rows: &[(&str, i64)]) {
    let mut interp = interp_for(src);
    for (op, want) in rows {
        match interp.call(op, &HostValue::all(&[])).map(|h| h.value) {
            Ok(eval::Value::Int(got)) => assert_eq!(got, *want, "`{op}`"),
            other => panic!("`{op}`: expected {want}, got {other:?}"),
        }
    }
}

/// `Mid` provides `Sp2` at its own `T` and writes no `name`; `V` writes one. `Sp2.name(3)` is
/// `V`'s, through `V`'s own `Sp2[T = Int64]`; `Mid.viaMid(v, 4)` reaches it through `Mid`'s
/// slot for `Sp2` at `V`'s instance.
#[test]
fn a_carriers_own_provision_answers() {
    assert_ints(
        r#"
namespace p0qgf.atparam.own
  import anthill.prelude.{Int64}
  sort Sp2
    sort T = ?
    operation name(x: T) -> Int64
  end
  sort Mid
    sort T = ?
    provides Sp2[T = T]
    operation other(m: Self) -> Int64 = 0
    operation viaMid(m: Self, x: T) -> Int64 = Sp2.name(x) + 100
  end
  sort V
    entity v
    provides Mid[T = Int64]
    operation name(x: Int64) -> Int64 = x * 2
  end
  operation direct() -> Int64 = Sp2.name(3)
  operation throughMid() -> Int64 = Mid.viaMid(v, 4)
  operation otherOf() -> Int64 = Mid.other(v)
end
"#,
        &[
            ("p0qgf.atparam.own.direct", 6),
            ("p0qgf.atparam.own.throughMid", 108),
            ("p0qgf.atparam.own.otherOf", 0),
        ],
    );
}

/// The program the crash was found with: `V` writes no `name` and `Sp2` gives none. It is
/// refused, as it is where `Mid` has no `other` (no values of its own); and given a default
/// `name`, it loads and runs the default.
#[test]
fn a_carrier_that_backs_no_member_is_refused() {
    let program_with = |default: &str, other: &str| {
        format!(
            r#"
namespace p0qgf.atparam.none
  import anthill.prelude.{{Int64}}
  sort Sp2
    sort T = ?
    operation name(x: T) -> Int64{default}
  end
  sort Mid
    sort T = ?
    provides Sp2[T = T]
{other}  end
  sort V
    entity v
    provides Mid[T = Int64]
  end
  operation drive() -> Int64 = Sp2.name(3)
end
"#
        )
    };
    let program = |default: &str| program_with(default, "    operation other(m: Self) -> Int64 = 0\n");
    let refused = load_errors_of(&program(""));
    assert_refused_naming(
        &refused,
        &["provides 'p0qgf.atparam.none.Sp2' but backs no operation 'p0qgf.atparam.none.Sp2.name'"],
        "`V` backs no `name`",
    );
    // The same refusals where `Mid` has no values of its own, but for the line they are at
    // (that program is a line shorter).
    let unlocated = |errs: Vec<String>| -> Vec<String> {
        errs.into_iter()
            .map(|e| match e.split_once(": ") {
                Some((at, rest)) if at.chars().all(|c| c.is_ascii_digit() || c == ':') => {
                    rest.to_string()
                }
                _ => e,
            })
            .collect()
    };
    assert_eq!(unlocated(refused), unlocated(load_errors_of(&program_with("", ""))));
    assert_ints(&program(" = 1"), &[("p0qgf.atparam.none.drive", 1)]);
}

/// A program where `Mid` writes `name` itself, and `name` reads `Sz` at `Mid`'s `T` through
/// `Mid`'s own requirement: the dictionary decides the answer, since no value does. `Sp2.name(3)`
/// is `Sz` at `Int64`, 10 + 50; `Sp2.name(v)` is `Sz` at `V`, 20 + 50.
const WITNESS: &str = r#"
namespace p0qgf.atparam.wit
  import anthill.prelude.{Int64}
  import anthill.realization.runtime.Dictionary
  sort Sz
    sort T = ?
    operation tagOf() -> Int64
  end
  sort IntSz
    provides Sz[T = Int64]
    operation tagOf() -> Int64 = 10
  end
  sort Sp2
    sort T = ?
    operation name(x: T) -> Int64
  end
  sort Mid
    sort T = ?
    requires Sz[T = T]
    provides Sp2[T = T]
OTHER    operation name(x: T) -> Int64 = Sz[T = T].tagOf() + 50
  end
  sort V
    entity v
    provides Mid[T = Int64]
    provides Sz[T = V]
    operation tagOf() -> Int64 = 20
  end
  operation atInt() -> Int64 = Sp2.name(3)
  operation atV() -> Int64 = Sp2.name(v)
  operation nameVia(d: Sp2, x: d.T) -> Int64 = Sp2.name(x)
  operation viaDictAtV() -> Int64 = nameVia(Dictionary.instance[Sp2[T = V]](), v)
end
"#;

/// [`WITNESS`] with `Mid`'s values of its own (`other(m: Self)`), or without.
fn witness(abstract_values: bool) -> String {
    WITNESS.replace(
        "OTHER",
        if abstract_values {
            "    operation other(m: Self) -> Int64 = 0\n"
        } else {
            ""
        },
    )
}

#[test]
fn a_member_of_the_sort_answers_at_either_type() {
    assert_ints(
        &witness(true),
        &[("p0qgf.atparam.wit.atInt", 60), ("p0qgf.atparam.wit.atV", 70)],
    );
}

/// `Dictionary.instance[Sp2[T = V]]()` is `Mid`'s dictionary at `T = V`, whose `Sz` is `V`'s.
/// `V`'s instance of `Mid` is at `T = Int64`, and is not it.
#[test]
fn a_dictionary_at_the_carriers_type_is_the_sorts_own() {
    assert_ints(&witness(true), &[("p0qgf.atparam.wit.viaDictAtV", 70)]);
}

/// CONTROL — where the sort provides the spec for its carriers (`C = Self`), the carrier's
/// instance of the sort answers (`Top.get(box(n: 7))` runs `Mid.get` in `Box`'s `Mid`).
#[test]
fn a_provision_for_its_carriers_is_still_the_carriers_instance() {
    assert_ints(
        r#"
namespace p0qgf.atparam.self
  import anthill.prelude.{Int64}
  sort Top
    sort C = ?
    operation get(c: C) -> Int64
  end
  sort Mid
    import p0qgf.atparam.self.Top
    provides Top[C = Self]
    operation midGet(m: Self) -> Int64
    operation get(m: Self) -> Int64 = midGet(m) * 10
  end
  sort Box
    import p0qgf.atparam.self.Mid
    entity box(n: Int64)
    provides Mid
    operation midGet(b: Self) -> Int64 = match b case box(n) -> n
  end
  operation probe() -> Int64 = Top.get(box(n: 7))
end
"#,
        &[("p0qgf.atparam.self.probe", 70)],
    );
}

/// CONTROL — [`WITNESS`] where `Mid` has no values of its own answers as it does with them.
#[test]
fn a_sort_with_no_abstract_values_answers_the_same() {
    assert_ints(
        &witness(false),
        &[
            ("p0qgf.atparam.wit.atInt", 60),
            ("p0qgf.atparam.wit.atV", 70),
            ("p0qgf.atparam.wit.viaDictAtV", 70),
        ],
    );
}
