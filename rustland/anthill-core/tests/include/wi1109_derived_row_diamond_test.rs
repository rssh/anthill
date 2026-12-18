//! Kernel-language §8.7, Instance coherence — "Two routes to `A[X]` agree unless a call site
//! deliberately says otherwise". `Mid1` and `Mid2` each forward to `Sp2` (`provides Sp2[T = T]`)
//! and each write a `name` of their own (`Sz[T = T].tagOf()` + 50, or + 500: 60 and 510 at
//! `Int64`). `V provides Mid1[T = Int64]` and `V provides Mid2[T = Int64]` give `V` one derived
//! provision of `Sp2[T = Int64]`, reached through both (WI-1109's derivation).
//!
//! Before, the derivation kept the route it met first, and the order the two `provides` are
//! written in chose the member, silently: `Sp2.name(3)` and the dispatch through
//! `Dictionary.instance[Sp2[T = Int64]]()` answered 60 written one way and 510 the other
//! (MEASURED 2026-12-18 at 7b4d8592b). At f0dca7791, before the derived row ran its spec's
//! member at all, a default on `Sp2.name` answered 1 in either order, and with none the call by
//! name answered by the order while the dispatch through the dictionary panicked.
//!
//! Now every route a derived provision is reached through is kept
//! (`typing::forwarded_rows_to_derive`, `KnowledgeBase::derived_provision_routes_of`), and two
//! routes that write two different members are refused at load
//! (`typing::member_of_the_derivation` → `ProviderSupplyRefusal::Routes`): at the call by name,
//! and where `Dictionary.instance` builds the dictionary (`typing::instance_supplier_tie`, whose
//! sentence `build_spec_dictionary_in` now reports instead of "no dictionary this scope can
//! build or hold"). A route that writes nothing says nothing, so it does not contradict one
//! that writes `name`. The programs, measured with the CLI:
//! `docs/measurements/077-s3b/derived-member/diamond*.anthill`.
//!
//! BACK-OUTS, each measured with this file through a temporary switch, since removed:
//!   * the routes the derivation keeps (`forwarded_rows_to_derive` recording no second route):
//!     five fail. `a_diamond_of_two_members_is_refused_at_load`,
//!     `a_diamond_with_no_default_is_refused_at_load`, `a_route_found_in_a_later_round_is_counted`
//!     and `the_dictionary_of_a_diamond_is_refused_where_it_is_built` load clean, and
//!     `a_route_that_writes_nothing_does_not_contradict_one_that_does` answers 1, not 60;
//!   * the walk reading the first route alone (`member_of_the_derivation`): the same five, the
//!     same way;
//!   * the check where the dictionary is built (`instance_supplier_tie` asking the bound
//!     operations only): `the_dictionary_of_a_diamond_is_refused_where_it_is_built` loads clean;
//!   * the sentence at the build (`build_spec_dictionary_in` saying "no dictionary this scope
//!     can build or hold"): the same test, its refusal naming no route.
//!
//! CONTROLS, passing in every configuration by design: `routes_to_one_member_answer_it`,
//! `the_carriers_own_member_settles_a_diamond`.

use crate::common::{assert_refused_naming, load_errors_of, run_int64};

/// `Mid1` and `Mid2`, each forwarding to `Sp2` with a `name` of its own: 60 and 510 at `Int64`.
const TWO_WRITERS: &str = r#"  sort Mid1
    sort T = ?
    requires Sz[T = T]
    provides Sp2[T = T]
    operation name(x: T) -> Int64 = Sz[T = T].tagOf() + 50
  end
  sort Mid2
    sort T = ?
    requires Sz[T = T]
    provides Sp2[T = T]
    operation name(x: T) -> Int64 = Sz[T = T].tagOf() + 500
  end
"#;

const V_MID1_FIRST: &str = "  sort V\n    entity v\n    provides Mid1[T = Int64]\n    provides Mid2[T = Int64]\n  end\n";
const V_MID2_FIRST: &str = "  sort V\n    entity v\n    provides Mid2[T = Int64]\n    provides Mid1[T = Int64]\n  end\n";

/// The call by name, and the dispatch through the dictionary `Dictionary.instance` builds.
const BOTH_ROUTES: &str = r#"  operation atInt() -> Int64 = Sp2.name(3)
  operation nameVia(d: Sp2, x: d.T) -> Int64 = Sp2.name(x)
  operation viaDictAtInt() -> Int64 = nameVia(Dictionary.instance[Sp2[T = Int64]](), 3)
"#;

/// The program in namespace `ns`: `Sz` (10 at `Int64`), `Sp2` with `name`'s default body
/// (`" = 1"`, or `""` for none), then `sorts`, then `entries`.
fn program(ns: &str, default: &str, sorts: &str, entries: &str) -> String {
    format!(
        r#"
namespace {ns}
  import anthill.prelude.{{Int64, String}}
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
    operation name(x: T) -> Int64{default}
  end
{sorts}{entries}end
"#
    )
}

/// Both entries of [`BOTH_ROUTES`] answer `want`.
fn assert_both_answer(src: &str, ns: &str, want: i64) {
    for entry in ["atInt", "viaDictAtInt"] {
        assert_eq!(run_int64(src, &format!("{ns}.{entry}")), Ok(want), "`{ns}.{entry}`");
    }
}

/// The refusal names `V`'s provision, each route with the member it writes, and the rule.
fn assert_refused_with_routes(errs: &[String], ns: &str, routes: &[(&str, &str)], why: &str) {
    let provision = format!("`{ns}.V` provides `{ns}.Sp2[T = Int64]` through");
    let each: Vec<String> = routes
        .iter()
        .map(|(member, through)| format!("`{ns}.{member}` through `{ns}.{through}`"))
        .collect();
    let mut tokens: Vec<&str> = vec![&provision, "Two routes to one provision must agree"];
    tokens.extend(each.iter().map(String::as_str));
    assert_refused_naming(errs, &tokens, why);
}

#[test]
fn a_diamond_of_two_members_is_refused_at_load() {
    for (ns, v) in [("wi1109.dd.def1", V_MID1_FIRST), ("wi1109.dd.def2", V_MID2_FIRST)] {
        let src = program(ns, " = 1", &format!("{TWO_WRITERS}{v}"), BOTH_ROUTES);
        assert_refused_with_routes(
            &load_errors_of(&src),
            ns,
            &[("Mid1.name", "Mid1"), ("Mid2.name", "Mid2")],
            "two routes that write two `name`s, whichever `provides` is written first",
        );
    }
}

#[test]
fn a_diamond_with_no_default_is_refused_at_load() {
    for (ns, v) in [("wi1109.dd.bl1", V_MID1_FIRST), ("wi1109.dd.bl2", V_MID2_FIRST)] {
        let src = program(ns, "", &format!("{TWO_WRITERS}{v}"), BOTH_ROUTES);
        assert_refused_with_routes(
            &load_errors_of(&src),
            ns,
            &[("Mid1.name", "Mid1"), ("Mid2.name", "Mid2")],
            "two routes that write two `name`s, with no default on `Sp2.name`",
        );
    }
}

/// `V provides Top[T = Int64]` and `Top provides Mid2[T = T]`: the route through `Top` reaches
/// `V`'s provision of `Sp2` a round after the one through `Mid1` derived it, and supplies
/// `Mid2.name`.
#[test]
fn a_route_found_in_a_later_round_is_counted() {
    let ns = "wi1109.dd.hop";
    let sorts = format!(
        "{TWO_WRITERS}  sort Top\n    sort T = ?\n    provides Mid2[T = T]\n  end\n  sort V\n    entity v\n    \
         provides Mid1[T = Int64]\n    provides Top[T = Int64]\n  end\n"
    );
    assert_refused_with_routes(
        &load_errors_of(&program(ns, " = 1", &sorts, BOTH_ROUTES)),
        ns,
        &[("Mid1.name", "Mid1"), ("Mid2.name", "Top")],
        "a second route two hops long",
    );
}

/// With no call by name in the file, the refusal is met where `Dictionary.instance` builds the
/// dictionary, at load, and says which routes.
#[test]
fn the_dictionary_of_a_diamond_is_refused_where_it_is_built() {
    let ns = "wi1109.dd.dict";
    let entries = r#"  operation nameVia(d: Sp2, x: d.T) -> Int64 = Sp2.name(x)
  operation viaDictAtInt() -> Int64 = nameVia(Dictionary.instance[Sp2[T = Int64]](), 3)
"#;
    let errs = load_errors_of(&program(ns, " = 1", &format!("{TWO_WRITERS}{V_MID1_FIRST}"), entries));
    assert_refused_naming(&errs, &["Dictionary.instance"], "the dictionary's construction");
    assert_refused_with_routes(
        &errs,
        ns,
        &[("Mid1.name", "Mid1"), ("Mid2.name", "Mid2")],
        "the dictionary of a diamond",
    );
}

/// `Mid2` forwards to `Sp2` and writes no `name`: its route says nothing, and `Mid1.name` answers
/// whichever `provides` is written first. Before, the route met first decided: with `Mid2`'s
/// first, the default ran (1).
#[test]
fn a_route_that_writes_nothing_does_not_contradict_one_that_does() {
    let silent = TWO_WRITERS.replace("    operation name(x: T) -> Int64 = Sz[T = T].tagOf() + 500\n", "");
    assert_ne!(silent, TWO_WRITERS);
    for (ns, v) in [("wi1109.dd.sil1", V_MID1_FIRST), ("wi1109.dd.sil2", V_MID2_FIRST)] {
        assert_both_answer(&program(ns, " = 1", &format!("{silent}{v}"), BOTH_ROUTES), ns, 60);
    }
}

/// CONTROL — `Left` and `Right` each forward to `Base`, which forwards to `Sp2` and writes
/// `name`: two routes, one member, which answers (60), with and without a default. Before, a
/// default ran (1) and, with none, the dispatch through the dictionary panicked, so this
/// passes back to the routes' fix; it pins that one member through two routes is no conflict.
#[test]
fn routes_to_one_member_answer_it() {
    let sorts = r#"  sort Base
    sort T = ?
    requires Sz[T = T]
    provides Sp2[T = T]
    operation name(x: T) -> Int64 = Sz[T = T].tagOf() + 50
  end
  sort Left
    sort T = ?
    provides Base[T = T]
  end
  sort Right
    sort T = ?
    provides Base[T = T]
  end
  sort V
    entity v
    provides Left[T = Int64]
    provides Right[T = Int64]
  end
"#;
    for (ns, default) in [("wi1109.dd.shared", " = 1"), ("wi1109.dd.sharedbl", "")] {
        assert_both_answer(&program(ns, default, sorts, BOTH_ROUTES), ns, 60);
    }
}

/// CONTROL — `V` writing its own `name` answers before both routes (`3 * 2`).
#[test]
fn the_carriers_own_member_settles_a_diamond() {
    let ns = "wi1109.dd.own";
    let v = V_MID1_FIRST.replace(
        "    provides Mid2[T = Int64]\n",
        "    provides Mid2[T = Int64]\n    operation name(x: Int64) -> Int64 = x * 2\n",
    );
    assert_ne!(v, V_MID1_FIRST);
    assert_both_answer(&program(ns, " = 1", &format!("{TWO_WRITERS}{v}"), BOTH_ROUTES), ns, 6);
}
