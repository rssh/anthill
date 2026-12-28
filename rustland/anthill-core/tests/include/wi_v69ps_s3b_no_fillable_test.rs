//! WI-20261127-V69PS (proposal 077 S3b) — `Fillable` IS REMOVED (decided with the user
//! 2026-12-19, "we should remove Fillable"; proposal 067's `Fillable` half withdrawn).
//!
//! `SortDomain` declares its own rule `fill(?x)`, the one `Fillable` declared, and provides
//! nothing. A tuple's `SortDomain` dictionary holds its components' `SortDomain` and their labels
//! itself, `Dictionary(c₁ … cₙ, impl: NamedTuple, labels: (l₁, …, lₙ))`, where it held them in a
//! `Fillable` dictionary in its chain's slot. Why: a call through a `Fillable` requirement was
//! never dispatched (a goal of its `fill` was refused at load, "not dispatched yet", from 077 S2c
//! on), and every type's `Fillable` was its own domain, through `SortDomain provides Fillable[T =
//! T]`. A generator supplied from outside the type is a rule of a spec its author declares
//! (proposal 077): `OnlyRed provides Pick[T = Colour] where rule pick(red) :- true end`.
//!
//! The programs, and what the build before the step and the build after it answer, are in
//! `docs/measurements/077-s3b/no-fillable/`.
//!
//! WHICH TESTS FAIL WHEN THE CHANGE IS BACKED OUT — MEASURED:
//!  * [S] the library's `sort Fillable` put back (`T` and `rule fill(?x)`), the rest as it is:
//!    [`fillable_is_declared_nowhere`] (its first program, the import, loads clean) and
//!    [`sort_domain_declares_its_own_fill`] (`Fillable` resolves).
//!  * The build before the step, its CLI on the same four programs (`nofill-*.anthill`): each
//!    says another thing — the import and `requires Fillable[T = X]` load, a provision of
//!    `Fillable` beside the sort's own `fill` is refused as read by nothing, and a goal of its
//!    `fill` as not dispatched yet.
//!
//! PASSING EITHER WAY, BY DESIGN: `SortDomainFill[T = Colour].fill(?x)` answers the three colours on
//! both builds: the step moves no answer of a program that names `SortDomain`. Every route of a
//! tuple's domain (`wi_hwd8a_tuple_domain_and_pattern_test`) answers alike on both builds too
//! (MEASURED, the measurement directory's `tuples*.anthill`).

use crate::common::{assert_refused_naming, definite_unary, load_errors_of, load_kb_with};

/// `body` in a namespace holding `Colour`.
fn program(ns: &str, body: &str) -> String {
    format!(
        "namespace v69ps.nofill.{ns}
  import anthill.prelude.{{Int64}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}
  sort Colour
    entity red
    entity green
    entity blue
  end
{body}end
"
    )
}

/// `Fillable` IS DECLARED NOWHERE: an import of it, a requirement of it, a provision of it and a
/// goal of its `fill` are each refused at load, naming it. FAILS under [S], and on the build
/// before the step, where each loaded or was refused for another reason.
#[test]
fn fillable_is_declared_nowhere() {
    for (ns, body, said) in [
        (
            "import",
            "  import anthill.reflect.{Fillable}\n",
            "unresolved import 'anthill.reflect.Fillable'",
        ),
        (
            "requires",
            "  sort D\n    operation at[X](x: X) -> Int64 requires anthill.reflect.Fillable[T = X] = 1\n  end\n",
            "names `anthill.reflect.Fillable`, which is declared nowhere",
        ),
        (
            "provides",
            "  sort Hue\n    entity h\n    rule fill(h) :- true\n    provides anthill.reflect.Fillable[T = Hue]\n  end\n",
            "unresolved name 'anthill.reflect.Fillable'",
        ),
        (
            "goal",
            "  rule r(?x) :- anthill.reflect.Fillable[T = Colour].fill(?x)\n",
            "unresolved type name 'anthill.reflect.Fillable'",
        ),
    ] {
        assert_refused_naming(&load_errors_of(&program(ns, body)), &[said], ns);
    }
}

/// `SortDomain` DECLARES ITS OWN `fill`: the member is `anthill.reflect.SortDomainFill.fill`, and
/// `anthill.reflect.Fillable` names nothing. FAILS under [S] (`Fillable` resolves, as it did
/// before the step). The answer of `SortDomainFill[T = Colour].fill(?x)`, the three colours, passes
/// either way by design (`nofill-own.anthill` answers them on both builds).
#[test]
fn sort_domain_declares_its_own_fill() {
    let mut kb = load_kb_with(&program(
        "own",
        "  rule colours(?x) :- SortDomainFill[T = Colour].fill(?x)\n",
    ));
    assert!(
        kb.try_resolve_symbol("anthill.reflect.SortDomainFill.fill").is_some(),
        "`SortDomain` declares `fill`",
    );
    assert!(
        kb.try_resolve_symbol("anthill.reflect.Fillable").is_none(),
        "`Fillable` is declared nowhere",
    );
    assert_eq!(definite_unary(&mut kb, "v69ps.nofill.own.colours").len(), 3, "the three colours");
}
