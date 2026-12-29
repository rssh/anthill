//! WI-20261127-DAPCN with WI-20261127-V69PS — A SORT WITH NO CONSTRUCTORS, AT A TYPED
//! VARIABLE. It had a domain (proposal 077 question 9, decided 2026-11-27; for `sort Base end`, user 2026-12-08: "Waiting type
//! check"). `sort Base end`, whose values are those of the sorts that require it, has a
//! `SortDomain`, and its `fill` was the outer-type test, `anthill.kernel.domain(?x, Base)`, as an
//! infinite primitive's is (`fill_derive::derive_no_constructors`): it held for a value of a sort
//! that requires `Base`, waited on an unbound value, and generated nothing. So a requirement
//! `SortDomain[T = Base]` is supplied, and a generic operation holding `requires SortDomain[T =
//! X]` is callable at `X = Base`.
//!
//! SINCE PROPOSAL 077.1 `Base` provides `SortDomainFill` (stage 2), whose `fill` gives no value,
//! and no `SortDomain` (stage 3): a value there is typechecked at load or refused. So a generic
//! operation holding `requires SortDomain[T = X]` is not callable at it. A row that cited a rule at
//! `Base` through `countIn` cites it at the type itself, `Wrap[T = Base].has(…)`.
//!
//! SINCE 077 S3b.6b++ `Base` IS CHECKED ONLY AT LOAD (decided with the user 2026-12-14: "No, typer
//! only", "WE HAVE NO DOMAIN, IT SHOULD BE ELIMINATED !!!"). Its `fill` and `check` hold of any
//! value, bound or not, and a column at `Base` runs no test: the typer refuses at load a value
//! whose sort does not require `Base` (`?x <=> 1` before `SortDomainFill[T = Base].fill(?x)`, "expected
//! Base, got Int64"). The rows below say where their assertions moved with it.
//!
//! Until then `Base` had none, and a citation at it was refused at load (S3.5d): `wi_atvc1`'s two
//! `PATTERN` rows, `viaEither[P = Base](boom("b"), 7)`, did not load.
//!
//! ONLY A SORT WITH NO TYPE PARAMETER AND NO OPERATION DECLARED ON IT OR ON A SORT IT REQUIRES. A
//! spec (`Ticker`), a sort with values of its own (`Mon`, whose operation returns one) and a sort
//! with a type parameter (`KV`) have none, and a citation at each is refused at load as before. A
//! spec's value is checked by its provider, a deep test not built (077 question 9, refined
//! 2026-12-05). A later load that declares an operation on `Base` is refused (`/code-review`).
//!
//! BACK-OUTS, MEASURED 2026-12-08 over wi_tests (10 683 rows run), each failing these rows and no
//! other (`docs/measurements/060.1-section9/s35d-base-backouts.py` applies each):
//!  * [N] no domain job for a sort with no constructors (`load::exit_sort_with_body`'s branch
//!    taken out): the three rows of the domain's use, the two later-load rows and the one-load
//!    provision row, each because `Base` has no domain, and `wi_atvc1`'s two `PATTERN` rows. The
//!    sorts-left-out row passes, BY DESIGN.
//!  * [C] every class of such a sort given the outer-type test (`why_no_domain_with_no_constructors`
//!    answering `None`: no decline, no later-load refusal): the sorts-left-out row, `Ticker`'s
//!    citation loading; the later operation's row; and `wi_q2c01`'s
//!    `a_rule_variable_typed_at_the_sort_is_refused`, whose refusal of `?x: Ticker` goes once
//!    `Ticker` has a domain.
//!  * [L] the later load's refusal answering nothing: the later operation's row, whose later load
//!    loads.
//!  * [K] the later load's refusal in its first form, any change of the sort's class: the later
//!    provision's row and `wi_szkv7`'s two rows, whose abstract `Handle` is given an equality by a
//!    later load; the one-load provision row, and three rows whose sorts with no constructors
//!    provide a spec at themselves in their own load (`wi_4zrtg`'s
//!    `a_later_load_registers_the_proof_records_one_call_registers` at `B`, `wi_cxr5b`'s
//!    `a_constructor_less_providers_own_provision_owes_nothing_in_either_order` at `MyBag`,
//!    `wi_s8cyd`'s `a_specs_laws_are_its_own_requirements` at `X`), each refused at the end of its
//!    own load; and the later operation's row, whose refusal names another reason.
//!  * [P] a sort with values of its own by a provision at itself declined again: the one-load
//!    provision row, the later provision's row and `wi_szkv7`'s two rows.

use anthill_core::kb::KnowledgeBase;

const PROGRAM: &str = r#"
namespace q9
  import anthill.prelude.{Int64, String, Error}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Base
  end
  -- A provider of `Base`: a `requires` searches for one (077 S3b.6b++, one search).
  sort BaseProvider
    provides Base
  end
  sort Boom
    requires Base
    entity boom(why: String)
  end
  sort Other
    requires Base
    entity other(n: Int64)
  end
  sort Wrap[T]
    rule el(?x: T) :- true
    rule has(?x: T) :- true
  end
RULES
  sort Driver
    operation countIn[X](v: X) -> Int64 effects {Error} requires SortDomain[T = X] =
      Wrap[T = X].has(v).takeN(5).length()
    operation countAt[X]() -> Int64 effects {Error} requires SortDomain[T = X] =
      Wrap[T = X].el.takeN(5).length()
OPS  end
end
"#;

/// `PROGRAM` with `rules` beside its sorts and `ops` in its `Driver`.
fn program(rules: &str, ops: &str) -> String {
    program_of(PROGRAM, rules, ops)
}

/// `base`, a `PROGRAM` of another `Base`, with `rules` beside its sorts and `ops` in its `Driver`.
fn program_of(base: &str, rules: &str, ops: &str) -> String {
    base.replace("RULES\n", rules).replace("OPS", ops)
}

/// Each answer of `<qn>(?x)`, asked at the raw door, which types it (077 S3.5c): `?x` printed
/// (`?` where it is unbound), paired with the residual goals, printed. Names are printed local
/// and a variable as `?`.
fn answers(kb: &mut KnowledgeBase, qn: &str) -> Vec<(String, Vec<String>)> {
    use anthill_core::kb::term::{Term, Var};
    let functor = kb.try_resolve_symbol(qn).unwrap_or_else(|| panic!("`{qn}` does not resolve"));
    let x_name = kb.intern("x");
    let x = kb.fresh_var(x_name);
    let x_term = kb.alloc(Term::Var(Var::Global(x)));
    let goal = kb.alloc(Term::Fn {
        functor,
        pos_args: smallvec::SmallVec::from_elem(x_term, 1),
        named_args: smallvec::SmallVec::new(),
    });
    let sols = kb
        .resolve(&[goal], &anthill_core::kb::resolve::ResolveConfig::default())
        .unwrap_or_else(|refused| panic!("`{qn}(?x)` is refused: {refused}"));
    let printed = |kb: &KnowledgeBase, v: &anthill_core::eval::Value| {
        let s = anthill_core::persistence::print::TermPrinter::new(kb).print_value(v);
        let s = ["q9.Boom.", "q9.Other.", "q9.", "anthill.kernel.", "anthill.prelude."]
            .iter()
            .fold(s, |s, p| s.replace(p, ""));
        // A variable's name is the resolver's: `?x_12` reads `?`.
        let mut out = String::new();
        let mut chars = s.chars().peekable();
        while let Some(c) = chars.next() {
            out.push(c);
            if c == '?' {
                while chars.peek().is_some_and(|c| c.is_alphanumeric() || *c == '_') {
                    chars.next();
                }
            }
        }
        out
    };
    sols.iter()
        .map(|sol| {
            let value = kb
                .answer_binding(x, &sol.subst)
                .map_or_else(|| "?".to_string(), |v| printed(kb, &v));
            (value, sol.residual.iter().map(|g| printed(kb, g)).collect())
        })
        .collect()
}

/// A RULE WITH A COLUMN AT ITS SORT'S PARAMETER IS CITED AT `Base` FROM AN OPERATION, and holds of
/// a value of each sort that requires `Base`: the value is typechecked, so nothing tests it.
///
/// A GENERIC OPERATION IS NOT CALLABLE THERE since proposal 077.1 stage 3: `countIn` writes
/// `requires SortDomain[T = X]`, which a citation of `has` at its own `X` asks, and `Base` provides
/// none. From 077 question 9 (2026-12-08) to that stage it was, and answered 1. A limit until the
/// caller tests what it passes (the rewrite of proposal 060): `has` itself only fills.
/// FAILS with `Base` given a `SortDomain` (the refusals).
#[test]
fn a_rule_is_cited_at_a_sort_with_no_constructors() {
    let at = |op: &str| program("", &format!("    operation at() -> Int64 effects {{Error}} = {op}\n"));
    for value in ["boom(\"b\")", "other(2)"] {
        let src = at(&format!("Wrap[T = Base].has({value}).takeN(5).length()"));
        assert_eq!(crate::common::run_int64(&src, "q9.Driver.at"), Ok(1), "{value}");
        crate::common::assert_refused_naming(
            &crate::common::load_errors_of(&at(&format!("countIn[X = Base]({value})"))),
            &["requirement `anthill.reflect.SortDomain[T = q9.Base]` cannot be supplied for call to `q9.Driver.countIn`"],
            value,
        );
    }
}

/// ITS `fill` HOLDS OF A VALUE THE TYPER TOOK, BOUND BEFORE IT OR AFTER: each answer is definite.
/// Since 077 S3b.6b++ the typer checks the value, and refuses at load one whose sort does not
/// require `Base`: `?x <=> 1` there. Until then the `fill` was the outer-type test, which checked
/// the bound value and waited on the unbound one. FAILS under [N]: the program is refused at load.
/// The refusal FAILS under 6b++'s [TT] and [TO] (the program loads).
#[test]
fn its_fill_holds_of_a_value_the_typer_took() {
    let mut kb = crate::common::load_kb_with(&program(
        "  rule checked(?x) :- ?x <=> boom(\"b\"), SortDomainFill[T = Base].fill(?x)\n  \
         rule waits(?x) :- SortDomainFill[T = Base].fill(?x), ?x <=> other(1)\n",
        "",
    ));
    assert_eq!(answers(&mut kb, "q9.checked"), vec![("boom(why: \"b\")".to_string(), vec![])]);
    assert_eq!(answers(&mut kb, "q9.waits"), vec![("other(n: 1)".to_string(), vec![])]);
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&program("  rule lit(?x) :- ?x <=> 1, SortDomainFill[T = Base].fill(?x)\n", "")),
        &["expected Base, got Int64"],
        "an `Int64` at `Base`",
    );
}

/// ITS `fill` GIVES NO VALUE (proposal 077.1 §1): asked of a variable with no value it is one
/// answer, the variable as it was, and the `fill` left waiting, as at every type whose values cannot
/// be listed; and a citation that counts the values of a column at `Base` raises the flounder. THE
/// CONTROL is `Int64`, whose `fill` waits with its test. From 077 S3b.6b++ to 077.1's stage 2 the
/// `fill` held, so the answer had no goal left and the count was 1. No TEST waits here: that is
/// `its_fill_holds_of_a_value_the_typer_took`. FAILS under [N]: the program is refused at load.
///
/// Since 077 S4 `Int64`'s domain is the one its declaration writes
/// (`stdlib/anthill/prelude/int64.anthill`), so what waits is the test that block's `fill` is
/// written over, `is_int64(?)`; until then it was the kernel's test, `domain(?, Int64)`. The
/// guard in front of the count's column is the kernel's still. With the `fill` written over the
/// block's `check`, as S4's step 3 was first built, the two goals `nonvar(?)` and
/// `check#SortDomain(?)` waited (user, 2026-12-24: question 6 of `docs/design/077-s4-plan.md`;
/// back-out [F] of `wi_v69ps_s4_primitive_domains_test`, whose header names the others that fail
/// this row: [J], [H] and [U]).
#[test]
fn its_fill_gives_no_value() {
    let src = program(
        "  rule generated(?x) :- SortDomainFill[T = Base].fill(?x)\n  \
         rule generatedInt(?x) :- SortDomainFill[T = Int64].fill(?x)\n",
        "    operation generatedAtBase() -> Int64 effects {Error} = Wrap[T = Base].el.takeN(5).length()\n    \
         operation generatedAtInt() -> Int64 effects {Error} = Wrap[T = Int64].el.takeN(5).length()\n",
    );
    let mut kb = crate::common::load_kb_with(&src);
    assert_eq!(
        answers(&mut kb, "q9.generated"),
        vec![("?".to_string(), vec!["apply_domain(Dictionary(impl: Base), ?)".to_string()])]
    );
    // THE CONTROL: `Int64`'s waiting check.
    assert_eq!(
        answers(&mut kb, "q9.generatedInt"),
        vec![("?".to_string(), vec!["is_int64(?)".to_string()])]
    );
    // What each count raises, printed: the flounder of the goals it could not discharge.
    let raised = |entry: &str| {
        let mut interp = crate::common::interp_for(&src);
        match interp.call(entry, &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
            Err(anthill_core::eval::EvalError::Raised { payload, .. }) => {
                anthill_core::persistence::print::TermPrinter::new(interp.kb()).print_value(&payload)
            }
            other => panic!("`{entry}` raises, got {other:?}"),
        }
    };
    let at_base = raised("q9.Driver.generatedAtBase");
    assert!(at_base.starts_with("relation_floundered(goals: [apply_domain("), "{at_base}");
    assert_eq!(
        raised("q9.Driver.generatedAtInt"),
        "relation_floundered(goals: [__domain_guard(?_, Int64), is_int64(?_)])"
    );
}

/// A SORT WITH NO CONSTRUCTORS THAT DECLARES AN OPERATION HAS NO DOMAIN, and a citation at it is
/// refused at load, as before: a spec (`Ticker`), a sort whose operation returns its own value
/// (`Mon`). PASSES under [N], BY DESIGN; FAILS under [C]. A sort with a type parameter and no
/// operation (`sort KV sort K = ? end`) had none too, until 077 S3b step 6b gave it the whole-type
/// test (`wi_v69ps_s3b6b_whole_type_test_test`).
#[test]
fn a_sort_with_an_operation_has_none() {
    for (decl, at) in [
        ("  sort Ticker\n    operation tick() -> Int64\n  end\n", "Ticker"),
        ("  sort Mon\n    operation unit(x: Int64) -> Self\n  end\n", "Mon"),
    ] {
        let src = program(decl, &format!("    operation run() -> Int64 effects {{Error}} = countAt[X = {at}]()\n"));
        let errs = crate::common::load_errors_of(&src);
        assert_eq!(errs.len(), 1, "{at}: one refusal, got {errs:#?}");
        let at_qn = at.replace("Int64", "anthill.prelude.Int64");
        crate::common::assert_refused_naming(
            &errs,
            &[&format!(
                "requirement `anthill.reflect.SortDomain[T = q9.{at_qn}]` cannot be supplied for call to \
                 `q9.Driver.countAt`"
            )],
            at,
        );
    }
}

/// A LATER LOAD THAT GIVES THE SORT AN OPERATION IS REFUSED: `Base`'s domain is the typer's test
/// alone (the outer-type test until 077 S3b.6b++), derived where it declared none, and a domain
/// once derived is not derived again; with an
/// operation `Base`'s values are no longer only those of the sorts that require it
/// (`fill_derive::refuse_no_constructor_domains_given_an_operation`, `/code-review`). THE CONTROL: the
/// same operation declared in the load that declares `Base` loads, and `Base` has no domain then.
/// FAILS under [L] and [C] (the later load loads), under [N] (`Base` has no domain, so there is
/// no test to keep), and under [K] (its refusal names another reason). FAILS under 077 S3b.6b++'s
/// [TO] (`wi_v69ps_s3b6pp_typer_only_test`), where the refusal names the outer-type test.
#[test]
fn a_later_load_that_gives_it_an_operation_is_refused() {
    let mut kb = crate::common::load_kb_with(&program("", ""));
    // A SECONDARY ENTRY (kernel-language §5.1): a `namespace` at `Base`'s address adds to its
    // scope; it may not declare a body-less operation, so `tick` has one.
    let later = "namespace q9.Base\n  import anthill.prelude.{Int64}\n  operation tick() -> Int64 = 1\nend\n";
    let errs = crate::common::rendered_load_errors(
        crate::common::load_in_a_later_call(&mut kb, later, Default::default())
            .expect_err("the later load gives `Base` an operation"),
    );
    crate::common::assert_refused_naming(
        &errs,
        &[
            "`q9.Base`'s domain is the check made only at load, derived when its chain declared no operation",
            // The reason the rule gives now: `tick` made `Base` a spec.
            "A later load changes that: a value typed at it is its provider",
        ],
        "a later operation",
    );
    // THE CONTROL: declared together, `Base` is a spec, and has no domain.
    let together = PROGRAM.replace("  sort Base\n  end\n", "  sort Base\n    operation tick() -> Int64\n  end\n");
    let together = program_of(&together, "", "    operation run() -> Int64 effects {Error} = countAt[X = Base]()\n");
    let errs = crate::common::load_errors_of(&together);
    crate::common::assert_refused_naming(
        &errs,
        &["requirement `anthill.reflect.SortDomain[T = q9.Base]` cannot be supplied for call to `q9.Driver.countAt`"],
        "together",
    );
}

/// A SORT THAT PROVIDES A SPEC AT ITSELF HAS THE CHECK TOO, IN ONE LOAD (the user, 2026-12-08).
/// `Base provides PartialEq[T = Base]` makes `Base` a sort with values of its own: an operation of
/// the spec receives one. It makes none, so `Base`'s values are still `Boom`'s and `Other`'s, and
/// `Base` takes the typer's test, the outer-type test until 077 S3b.6b++
/// (`typing::own_values_by_a_provision_alone`). The same program
/// in two loads has it too (the later provision's row): one rule decides both
/// (`fill_derive::why_no_domain_with_no_constructors`). FAILS under [P] (a sort with values of its own by a
/// provision declined again): the program is refused, `Base` with no domain (measured before
/// proposal 077.1, over a call of `countIn`), under [N], and under [K], whose refusal at the end of the load takes `Base` for a sort whose
/// class changed.
#[test]
fn a_sort_that_provides_a_spec_at_itself_has_the_check_in_one_load() {
    let base = PROGRAM.replace(
        "  sort Base\n  end\n",
        "  sort Base\n    import anthill.prelude.{Eq, PartialEq}\n    provides PartialEq[T = Base]\n    \
         provides Eq[T = Base]\n  end\n",
    );
    let src = program_of(
        &base,
        "  rule checked(?x) :- ?x <=> boom(\"b\"), SortDomainFill[T = Base].fill(?x)\n",
        "    operation boomAtBase() -> Int64 effects {Error} = Wrap[T = Base].has(boom(\"b\")).takeN(5).length()\n",
    );
    assert_eq!(crate::common::run_int64(&src, "q9.Driver.boomAtBase"), Ok(1));
    let mut kb = crate::common::load_kb_with(&src);
    assert_eq!(answers(&mut kb, "q9.checked"), vec![("boom(why: \"b\")".to_string(), vec![])]);
}

/// A LATER PROVISION AT THE SORT IS NOT REFUSED, AND ITS FILL STILL CHECKS: `wi_szkv7` gives an
/// abstract sort an equality in a later load, and so does this row, at `Base`. The provision makes
/// `Base` a sort with values of its own and adds no value, so `Base` keeps its test, the typer's
/// since 077 S3b.6b++ (`fill_derive::refuse_no_constructor_domains_given_an_operation`'s doc). FAILS when the refusal asks
/// whether the sort's class changed (its first form, [K]): the later load is refused, as two of
/// `wi_szkv7`'s rows were; and under [P], which refuses it for the same reason. FAILS under [N]
/// too: `Base` has no domain to cite. PASSES under [L], BY DESIGN.
#[test]
fn a_later_provision_at_the_sort_loads_and_its_fill_still_checks() {
    let mut kb = crate::common::load_kb_with(&program(
        "  rule checked(?x) :- ?x <=> boom(\"b\"), SortDomainFill[T = Base].fill(?x)\n",
        "",
    ));
    let later = "namespace q9.Base\n  import anthill.prelude.{Eq, PartialEq}\n  provides PartialEq[T = Base]\n  \
                 provides Eq[T = Base]\nend\n";
    crate::common::expect_loaded(crate::common::load_in_a_later_call(&mut kb, later, Default::default()));
    assert_eq!(answers(&mut kb, "q9.checked"), vec![("boom(why: \"b\")".to_string(), vec![])]);
}
