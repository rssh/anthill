//! A RULE IS AN OPERATION, SO THE RULES THAT A SORT DECLARES ARE IN ITS DICTIONARY (decided with
//! the user 2026-12-27; kernel-language §5.3 said the first half already). WI-20261228-0SEQ1.
//!
//! The class of a sort (`typing::sort_class`, proposal 074 §2) counts a rule as it counts an
//! operation: a sort with no constructors that declares only rules has a dictionary. Until then
//! the class read `operation`s alone, so `SortDomain`, whose members are the rules `fill` and
//! `check`, had none: `f(red)` loaded for `f(x: SortDomain[T = Colour])`, and
//! `Dictionary.instance[SortDomain[T = Colour]]()` was refused.
//!
//! FIVE ANSWERS FOLLOW FROM IT (the user, 2026-12-28), each read where an operation was read:
//!
//! 1. a rule declared with no body counts as an operation with no body: a sort that declares
//!    one, and that no sort provides, is not its own provider;
//! 2. a typed variable of a rule head counts as a parameter: `rule round(?s: Shape) :- false` in
//!    `sort Shape` receives on `Shape`, which has its providers' values then;
//! 3. a provision of a spec that declares a rule, at the sort itself, gives the sort its values;
//! 4. a spec that declares a rule is no marker: a goal of a rule body whose requirement of it
//!    stands at a type that nothing in the rule gives is refused at load;
//! 5. a call of another operation of a sort that declares a rule with no body, at a type where
//!    no sort provides it, is refused at load.
//!
//! The typed rules are the CONTROL: a `SortDomain` given to a rule with a type parameter, `fill`
//! and `check`, a `where` block of a provision, and a goal through a spec at a type answer as
//! they did ([`the_typed_rules_answer_as_before`], and the tests named `wi_v69ps`).
//!
//! ── WHICH TESTS FAIL WHEN EACH PART IS BACKED OUT ──────────────────────────────────
//!
//! MEASURED 2026-12-28, twice; what each run printed is in
//! `docs/measurements/077.1-rest-of-sortdomain/trial-rule-is-operation/after/`. First with a
//! temporary switch per part in one optimized build, since removed, over the 390 tests that this
//! file and the files named `wi_v69ps`, `wi_2ksaa`, `wi_9bkz4` and `wi_bvg8m` had then, and the
//! unit test `typing::tests::class_memo_tests` (`backouts.sh`, `backouts.txt`). Then, for what was
//! written after it (the last test of this file with the correction it holds, and three rows of
//! `wi_9bkz4`), with a back-out made in the source and taken out again, over the 391 tests of
//! those files (`backouts-final.txt`: answers 1, 2, 3 and 5, and the correction). With no part
//! backed out none fails, under each of the three load recipes.
//!
//! * The class reading `operation`s alone (`typing::sort_class`): 13 fail, and the unit test —
//!   [`t1_the_provider_of_sortdomain_is_a_value_typed_at_it`],
//!   [`t2_the_provider_of_a_spec_of_rules_is_a_value_typed_at_it`],
//!   [`t3_a_providers_value_is_no_value_of_a_spec_of_rules`],
//!   [`a_sort_whose_declared_rule_has_no_clause_is_no_provider_of_itself`],
//!   [`a_sort_of_rules_with_clauses_is_its_own_provider`],
//!   [`a_rule_with_no_variable_typed_at_its_sort_gives_the_sort_no_values`],
//!   [`a_provision_of_a_spec_of_rules_at_the_sort_itself_gives_the_sort_its_values`]; and in the
//!   older files `wi_2ksaa_dictionary_instance_test`'s
//!   `dictionary_instance_refuses_what_has_no_dictionary` and
//!   `a_constant_is_refused_where_dictionary_instance_is` (the rows of
//!   `anthill.logic.Constructive` and `Classical`), `wi_9bkz4_sealed_bodies_test`'s
//!   `a_provision_that_moves_a_sealed_sort_to_another_class_is_refused` (the rule's row),
//!   `wi_v69ps_s3b6b_whole_type_test_test`'s `a_sort_with_a_rule_is_a_spec_whatever_its_parameters`
//!   and `a_spec_with_rule_members_is_no_marker`, and `wi_v69ps_s3b_one_domain_per_sort_test`'s
//!   `a_value_of_a_sort_with_a_domain_is_no_sortdomain_value`.
//! * A rule read of a namespace as of a sort (`typing::sort_chain_declares_a_rule`'s kind): 1
//!   fails, [`a_namespace_that_holds_a_rule_has_no_dictionary`].
//! * Answer 1, a rule declared with no clause not refused where nothing provides its sort
//!   (`synth::own_dictionary_of_unprovided_sort`): 3 fail,
//!   [`a_sort_whose_declared_rule_has_no_clause_is_no_provider_of_itself`] and the two of
//!   `wi_2ksaa`.
//! * The clauses stored since a seal not read for the sort they are written in
//!   (`sealed::sorts_a_later_load_moves`): 1 fails, the rule's row of `wi_9bkz4`.
//! * Answer 2, the types written at a rule head not read (`typing::a_rule_receives_on_the_sort`):
//!   2 fail, [`a_rule_with_a_variable_typed_at_its_sort_gives_the_sort_its_providers_values`] and
//!   two rows of `wi_9bkz4`'s test; and the unit test.
//! * Answer 3, a provision of a spec of rules at the sort itself not counted
//!   (`typing::row_provides_at_itself`): 2 fail,
//!   [`a_provision_of_a_spec_of_rules_at_the_sort_itself_gives_the_sort_its_values`] and one row
//!   of `wi_9bkz4`'s test.
//! * Answer 4, a spec that declares only rules read as a marker (`typing::spec_is_a_marker`): 1
//!   fails, [`a_spec_that_declares_a_rule_is_no_marker`].
//! * Answer 5, a rule with no body not counted among the members that owe a provider
//!   (`typing::spec_has_an_abstract_member`): 1 fails,
//!   [`a_call_into_a_sort_whose_rule_has_no_body_owes_a_provider`]. With it backed out the three
//!   tests of `wi_bvg8m_spec_laws_test` that load its program pass as they do with it: the rule
//!   with no body is in a spec of its own there since this change (its header says why).
//! * The rules of the specs that a sort provides read as the sort's own, in answer 1 or in
//!   answer 5 (`load::spec_rule_members` in place of `typing::first_rule_with_no_clause` or of
//!   `typing::sort_declares_a_rule_with_no_clause`): 1 fails either way,
//!   [`a_rule_with_no_body_of_a_provided_spec_is_not_the_sorts_own`].
//! * A rule not read where a sort's values come from a provision alone
//!   (`typing::own_values_by_a_provision_alone`): 1 fails,
//!   [`a_sort_with_no_constructors_that_writes_its_own_sortdomain`].
//! * The memo of a sort's class not forgotten where the types of a rule head are stored
//!   (`KnowledgeBase::install_rule_type_bounds`): the unit test fails, and no test of a program:
//!   each load stores those types right after the clause, before the class is asked.
//!
//! Pass under every one, by design: [`the_typed_rules_answer_as_before`], the control; and under
//! the first, [`a_namespace_that_holds_a_rule_has_no_dictionary`], a namespace having no
//! dictionary there either.

use anthill_core::eval::{HostValue, Interpreter, Value};

use crate::common::{interp_for, load_errors_of, load_kb_with, show_value, shown_rows};

fn shown(interp: &mut Interpreter, op: &str) -> String {
    let v: Value = match interp.call(op, &HostValue::all(&[])).map(|h| h.value) {
        Ok(v) => v,
        Err(e) => panic!("`{op}`: {e:?}"),
    };
    show_value(interp.kb(), &v)
}

/// Every answer of the unary relation `qn`, rendered, each one definite.
fn definite_rows(src: &str, qn: &str) -> Vec<String> {
    let mut kb = load_kb_with(src);
    shown_rows(&mut kb, qn)
        .into_iter()
        .map(|(row, definite)| {
            assert!(definite, "`{qn}`: the answer `{row}` is conditional");
            row
        })
        .collect()
}

fn refused(src: &str) -> Vec<String> {
    let errors = load_errors_of(src);
    assert!(!errors.is_empty(), "expected a refusal of:\n{src}");
    errors
}

fn says(errors: &[String], text: &str) -> bool {
    errors.iter().any(|e| e.contains(text))
}

// ── The target programs ──────────────────────────────────────────────────────────────

const T1: &str = r#"
namespace test.rio.t1
  import anthill.prelude.{Int64}
  import anthill.reflect.{SortDomain, SortDomainFill}
  import anthill.realization.runtime.Dictionary

  sort Colour
    entity red
    entity green
  end

  operation colourDomain() -> SortDomain[Colour] = Dictionary.instance[SortDomain[Colour]]()
  operation f(x: SortDomain[Colour]) -> Int64 = 1
  operation g() -> Int64 = f(colourDomain())
end
"#;

/// T1 — THE PROVIDER OF `SortDomain[Colour]` IS A VALUE TYPED AT IT: `Dictionary.instance` builds
/// it, an operation returns it, and a parameter typed `SortDomain[Colour]` takes it. FAILS with
/// the class reading `operation`s alone: refused, "nothing in `SortDomain`'s chain declares an
/// operation, so it has no dictionary". It holds the provider of `SortDomainFill[Colour]`, which
/// `SortDomain` requires (proposal 077.1).
#[test]
fn t1_the_provider_of_sortdomain_is_a_value_typed_at_it() {
    let mut interp = interp_for(T1);
    assert_eq!(shown(&mut interp, "test.rio.t1.g"), "1");
    assert_eq!(shown(&mut interp, "test.rio.t1.colourDomain"), "Dictionary(Dictionary(impl: Colour), impl: Colour)");
}

const T2: &str = r#"
namespace test.rio.t2
  import anthill.prelude.{Int64, Error, List}
  import anthill.reflect.{SortDomain, SortDomainFill}
  import anthill.realization.runtime.Dictionary

  sort Pick[T]
    rule pick(?x)
  end

  sort Colour
    entity red
    entity green

    provides Pick[Colour] where
      rule pick(red) :- true
    end
  end

  sort Alt
    provides Pick[Colour] where
      rule pick(green) :- true
    end
  end

  operation pickOfColour() -> Pick[Colour] = Dictionary.instance[Pick[Colour]]()
  rule viaPick(?x) :- Pick[Colour].pick(?x)

  rule picks[A](?x: A) :- Pick[T = A], Pick.pick(?x)
  sort Driver
    operation listPicks[X]() -> List[(x: X)] effects {Error} requires Pick[T = X], SortDomain[T = X] =
      picks[A = X]().takeN(10).collect()
    operation handed(d: Pick[Colour]) -> List[(x: Colour)] effects {Error} = listPicks[X = Colour]()
    operation viaOwn() -> List[(x: Colour)] effects {Error} = handed(Dictionary.instance[Pick[Colour]]())
    operation viaAlt() -> List[(x: Colour)] effects {Error} =
      handed(Dictionary.instance[Pick[Colour], Pick = Alt]())
  end
end
"#;

/// T2 — THE SAME OF A PROGRAM'S SPEC OF RULES: `Dictionary.instance[Pick[Colour]]()` is
/// `Colour`'s provider, and a parameter typed `Pick[Colour]` takes it, or the one a bracket names
/// (`Pick = Alt`), whose clauses the rule then runs. The goal through the spec at a type,
/// `Pick[Colour].pick(?x)`, answers `red` as it did (a control, by design). FAILS with the class
/// reading `operation`s alone: the program is refused at each `Dictionary.instance`.
#[test]
fn t2_the_provider_of_a_spec_of_rules_is_a_value_typed_at_it() {
    assert_eq!(definite_rows(T2, "test.rio.t2.viaPick"), ["red"]);
    let mut interp = interp_for(T2);
    assert_eq!(shown(&mut interp, "test.rio.t2.pickOfColour"), "Dictionary(impl: Colour)");
    assert_eq!(shown(&mut interp, "test.rio.t2.Driver.viaOwn"), "[(x: red)]");
    assert_eq!(shown(&mut interp, "test.rio.t2.Driver.viaAlt"), "[(x: green)]");
}

fn t3(ns: &str, body: &str) -> String {
    format!(
        r#"
namespace test.rio.{ns}
  import anthill.prelude.{{Int64, Additive}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}

  sort Colour
    entity red
    entity green
  end
{body}
end
"#
    )
}

/// T3 — A VALUE OF A SORT THAT PROVIDES A SPEC OF RULES IS NO VALUE OF THE SPEC: `f(red)` for
/// `f(x: SortDomain[Colour])` is refused at load, with the sentence that refuses `h(3)` for
/// `h(x: Additive[Int64])`. And a rule variable is typed at the spec's member, as at any spec:
/// `?x: SortDomain` is refused, and `?x: SortDomain.T` loads. FAILS with the class reading
/// `operation`s alone: `f(red)` loads and `g()` is 1, `?x: SortDomain` loads, and `?x:
/// SortDomain.T` is refused ("is not a spec over a parameter"). The `Additive` row passes either
/// way, by design: it is the sentence the first row is held to.
#[test]
fn t3_a_providers_value_is_no_value_of_a_spec_of_rules() {
    const SENTENCE: &str = "is a spec over its parameter `T`";
    let errors = refused(&t3(
        "t3",
        "  operation f(x: SortDomain[Colour]) -> Int64 = 1\n  operation g() -> Int64 = f(red)",
    ));
    assert!(says(&errors, "expected SortDomain[T = Colour], got Colour"), "{errors:#?}");
    assert!(says(&errors, &format!("`anthill.reflect.SortDomain` {SENTENCE}")), "{errors:#?}");
    let errors = refused(&t3(
        "t3h",
        "  operation h(x: Additive[Int64]) -> Int64 = 1\n  operation g() -> Int64 = h(3)",
    ));
    assert!(says(&errors, &format!("`anthill.prelude.Additive` {SENTENCE}")), "{errors:#?}");

    let errors = refused(&t3("t3r", "  rule r(?x: SortDomain) :- true"));
    assert!(
        says(&errors, "a rule variable is typed `anthill.reflect.SortDomain`, a spec over its parameter `T`"),
        "{errors:#?}"
    );
    let errors = load_errors_of(&t3("t3m", "  rule r(?x: SortDomain.T) :- true"));
    assert!(errors.is_empty(), "`?x: SortDomain.T` requires `SortDomain` of the value's sort: {errors:#?}");
}

const T4: &str = r#"
namespace test.rio.t4
  import anthill.prelude.{Bool, List}

  sort Colour
    entity red
    entity green
  end

  rule anyC(?c: Colour) :- true
  rule dupT[E](?l: List[E]) :- ?l <=> [?x, ?x]
  rule viaDupT(?l: List[Bool]) :- dupT(?l)
end
"#;

/// CONTROL, PASSES EITHER WAY BY DESIGN — the typed rules answer as before: a typed column
/// enumerates its sort, and a rule with a type parameter is given the `SortDomain` of the type
/// its caller fixes.
#[test]
fn the_typed_rules_answer_as_before() {
    assert_eq!(definite_rows(T4, "test.rio.t4.anyC"), ["red", "green"]);
    assert_eq!(definite_rows(T4, "test.rio.t4.viaDupT"), ["[true, true]", "[false, false]"]);
}

// ── A sort of rules that nothing provides ────────────────────────────────────────────

/// A SORT THAT NOTHING PROVIDES IS ITS OWN PROVIDER ONLY WHERE EACH OF ITS MEMBERS HAS SOMETHING
/// TO RUN (kernel-language §8.2), and a rule declared with no clause of its own has not: a
/// provider's clauses answer it (§8.7). `anthill.logic.Classical` declares three such rules and
/// nothing provides it, so a sort that requires it cannot be built, as before the class counted
/// rules, and `Dictionary.instance[Classical]()` is refused; so is `Dictionary.instance[Pick[T =
/// Colour]]()` where nothing provides `Pick`. FAILS with the refusal backed out
/// (`synth::own_dictionary_of_unprovided_sort`), where the three load: `mk()` is `tag(n: 1)`, and
/// the two dictionaries are `Dictionary(impl: Classical)` and `Dictionary(impl: Pick)`. FAILS
/// with the class reading `operation`s alone too, by the text: the three are refused there with
/// other sentences ("no impl provides", "so it has no dictionary").
#[test]
fn a_sort_whose_declared_rule_has_no_clause_is_no_provider_of_itself() {
    const NOTHING_TO_RUN: &str = "nothing provides `anthill.logic.Classical.Classical`, and its rule \
                                  `anthill.logic.Classical.Classical.contradiction` has no clause to run";
    let errors = refused(
        r#"
namespace test.rio.req
  import anthill.prelude.{Int64}
  import anthill.logic.Classical.{Classical}
  sort Tag
    requires Classical
    entity tag(n: Int64)
  end
  operation mk() -> Tag = tag(n: 1)
end
"#,
    );
    assert!(says(&errors, NOTHING_TO_RUN), "{errors:#?}");
    let errors = refused(
        r#"
namespace test.rio.inst
  import anthill.logic.Classical.{Classical}
  import anthill.realization.runtime.Dictionary
  operation cl() -> Classical = Dictionary.instance[Classical]()
end
"#,
    );
    assert!(says(&errors, NOTHING_TO_RUN), "{errors:#?}");
    let errors = refused(
        r#"
namespace test.rio.unprovided
  import anthill.realization.runtime.Dictionary
  sort Colour
    entity red
  end
  sort Pick[T]
    rule pick(?x)
  end
  operation d() -> Pick[Colour] = Dictionary.instance[Pick[Colour]]()
end
"#,
    );
    assert!(
        says(&errors, "expected the dictionary of `Pick[T = Colour]`, got no impl provides test.rio.unprovided.Pick"),
        "{errors:#?}"
    );
}

const MODULE_OF_RULES: &str = r#"
namespace test.rio.module
  import anthill.prelude.{Int64}
  import anthill.realization.runtime.Dictionary
  sort Rules
    rule good(1) :- true
    rule good(2) :- true
  end
  sort Tag
    requires Rules
    entity tag(n: Int64)
  end
  operation mk() -> Tag = tag(n: 1)
  operation d() -> Rules = Dictionary.instance[Rules]()
  rule viaGood(?x) :- Rules.good(?x)
end
"#;

/// A SORT OF RULES WITH CLAUSES OF THEIR OWN, THAT NOTHING PROVIDES, IS ITS OWN PROVIDER, as a
/// sort of operations with bodies is (a module, kernel-language §8.2): a sort that requires it is
/// built, and `Dictionary.instance[Rules]()` is `Dictionary(impl: Rules)`. FAILS with the class
/// reading `operation`s alone: the construction is refused, "no impl provides
/// test.rio.module.Rules", and so is the dictionary. The goal `Rules.good(?x)` answers 1 and 2
/// either way, by design.
#[test]
fn a_sort_of_rules_with_clauses_is_its_own_provider() {
    assert_eq!(definite_rows(MODULE_OF_RULES, "test.rio.module.viaGood"), ["1", "2"]);
    let mut interp = interp_for(MODULE_OF_RULES);
    assert_eq!(shown(&mut interp, "test.rio.module.mk"), "tag(n: 1)");
    assert_eq!(shown(&mut interp, "test.rio.module.d"), "Dictionary(impl: Rules)");
}

// ── What is no sort ──────────────────────────────────────────────────────────────────

/// A NAMESPACE'S RULES GIVE IT NO DICTIONARY, as its operations give it none: the class is asked
/// of a namespace too, and reads a rule of a sort alone (`typing::sort_chain_declares_a_rule`). A
/// namespace written where a type is expected is refused as one whatever its class; what the
/// class decides is the sentence beside that refusal, held here as it was. FAILS with the kind
/// not asked: the namespace is classed a sort with a dictionary that nothing provides, its own
/// provider, and the second sentence is not printed. Passes with the class reading `operation`s
/// alone, by design.
#[test]
fn a_namespace_that_holds_a_rule_has_no_dictionary() {
    let errors = refused(
        r#"
namespace test.rio.lib
  import anthill.prelude.{Int64}
  rule r(1) :- true
  operation one() -> Int64 = 1
end

namespace test.rio.user
  import anthill.realization.runtime.Dictionary
  operation d() -> test.rio.lib = Dictionary.instance[test.rio.lib]()
end
"#,
    );
    assert!(says(&errors, "`test.rio.lib` names no type here: it is a namespace"), "{errors:#?}");
    assert!(
        says(&errors, "nothing in `lib`'s chain declares an operation, so it has no dictionary"),
        "{errors:#?}"
    );
}

// ── A rule that receives on its sort (decided 2026-12-28) ────────────────────────────

fn interface(ns: &str, shape: &str, member: &str, outside: &str) -> String {
    format!(
        r#"
namespace test.rio.{ns}
  import anthill.prelude.{{Int64, List}}
  sort {shape}
{member}
  end
  sort Circle
    entity circle(r: Int64)
    provides {provided}
  end
{outside}
  operation f(x: {provided}) -> Int64 = 1
  operation g() -> Int64 = f(circle(r: 1))
end
"#,
        provided = if shape == "Shape[T]" { "Shape[Int64]" } else { "Shape" },
    )
}

/// `g()` of [`interface`], where a `Circle` is given to a parameter typed at the sort.
fn circle_given(ns: &str, shape: &str, member: &str, outside: &str) -> String {
    let mut interp = interp_for(&interface(ns, shape, member, outside));
    shown(&mut interp, &format!("test.rio.{ns}.g"))
}

/// A TYPED VARIABLE OF A RULE HEAD COUNTS AS A PARAMETER OF AN OPERATION (decided with the user
/// 2026-12-28). A sort with no constructors one of whose rules has a variable of its rule head
/// typed at the sort itself has values of its own, those of the sorts that provide it, as a sort
/// with `operation area(s: Shape)` has (kernel-language §8.2): `f(x: Shape)` takes a `Circle`.
/// The variable may stand second, and the sort may have a type parameter.
///
/// FAILS with the rule's head not read (`typing::a_rule_receives_on_the_sort` answering no): each
/// of the three is refused, "expected Shape, got Circle", and "a rule variable is typed … a sort
/// with a dictionary and no parameter". The operation's row passes either way, by design: it is
/// the answer the rule's rows are held to.
#[test]
fn a_rule_with_a_variable_typed_at_its_sort_gives_the_sort_its_providers_values() {
    assert_eq!(circle_given("ifaceop", "Shape", "    operation area(s: Shape) -> Int64 = 3", ""), "1");
    assert_eq!(circle_given("ifacerule", "Shape", "    rule round(?s: Shape) :- false", ""), "1");
    assert_eq!(circle_given("ifacesecond", "Shape", "    rule sized(?n: Int64, ?s: Shape) :- false", ""), "1");
    assert_eq!(circle_given("ifaceparam", "Shape[T]", "    rule round(?s: Shape[T]) :- false", ""), "1");
}

/// THE OTHER HALF — a rule with no variable typed at its sort receives none of its values, as
/// `operation big() -> Int64` does not: the sort is a sort with a dictionary, a value typed at it
/// is its provider, and a `Circle` is refused there. So is a rule typed at another sort, and one
/// typed at a list of the sort (an operation's parameter `l: List[Shape]` is no receiver either).
/// The same typed rule written OUTSIDE the sort is not the sort's, and the sort, which then
/// declares nothing, takes its providers' values.
///
/// The untyped rule's row FAILS with the class reading `operation`s alone (`typing::sort_class`):
/// the program loads and `g()` is 1. Every row passes with the rule's head not read, by design:
/// none of these rules receives on the sort.
#[test]
fn a_rule_with_no_variable_typed_at_its_sort_gives_the_sort_no_values() {
    for (ns, member) in [
        ("ifaceopfree", "    operation big() -> Int64 = 100"),
        ("ifaceuntyped", "    rule big(?n) :- ?n = 100"),
        ("ifaceother", "    rule big(?n: Int64) :- ?n = 100"),
        ("ifacelist", "    rule all(?l: List[Shape]) :- false"),
    ] {
        let errors = refused(&interface(ns, "Shape", member, ""));
        assert!(says(&errors, "expected Shape, got Circle"), "{ns}: {errors:#?}");
        assert!(says(&errors, &format!("`test.rio.{ns}.Shape` has a dictionary and no parameter")), "{ns}: {errors:#?}");
    }
    assert_eq!(circle_given("ifaceout", "Shape", "", "  rule round(?s: Shape) :- false"), "1");
}

// ── A provision of a spec of rules at the sort itself (decided 2026-12-28) ───────────

fn provided_at_itself(ns: &str, spec: &str, h: &str) -> String {
    format!(
        r#"
namespace test.rio.{ns}
  import anthill.prelude.{{Int64}}
{spec}
  sort H
{h}
  end
  sort G
    entity g
    provides H
  end
  operation f(x: H) -> Int64 = 1
  operation viaG() -> Int64 = f(g)
end
"#
    )
}

const PICK: &str = "  sort Pick[T]\n    rule pick(?x)\n  end";
const CODE: &str = "  sort Code[T]\n    operation code() -> Int64\n  end";

/// A PROVISION OF A SPEC THAT DECLARES A RULE, AT THE SORT ITSELF, GIVES THE SORT ITS VALUES, as
/// one of a spec that declares an operation does (decided with the user 2026-12-28;
/// kernel-language §8.2, "one a `provides` binding a spec's parameter to the sort itself brings").
/// `H` declares the rule `pick` and provides `Pick[H]`: `f(x: H)` takes a value of `G`, which
/// provides `H`. Without the provision `H` is a sort with a dictionary, and the value is refused.
///
/// The first row FAILS with the provision read for an `operation` alone
/// (`typing::row_provides_at_itself`): refused, "expected H, got G". The operation's two rows
/// pass either way, by design: they are the answers the rule's rows are held to. So does the
/// row with the rule in the provision's block, where `H` itself declares nothing; and the two
/// rows with no provision.
#[test]
fn a_provision_of_a_spec_of_rules_at_the_sort_itself_gives_the_sort_its_values() {
    let via_g = |ns: &str, spec: &str, h: &str| {
        let mut interp = interp_for(&provided_at_itself(ns, spec, h));
        shown(&mut interp, &format!("test.rio.{ns}.viaG"))
    };
    assert_eq!(via_g("selfrule", PICK, "    provides Pick[H]\n    rule pick(?x) :- false"), "1");
    assert_eq!(via_g("selfop", CODE, "    provides Code[H]\n    operation code() -> Int64 = 1"), "1");
    assert_eq!(
        via_g("selfblock", PICK, "    provides Pick[H] where\n      rule pick(?x) :- false\n    end"),
        "1"
    );
    for (ns, spec, h) in [
        ("noselfrule", PICK, "    rule pick(?x) :- false"),
        ("noselfop", CODE, "    operation code() -> Int64 = 1"),
    ] {
        let errors = refused(&provided_at_itself(ns, spec, h));
        assert!(says(&errors, "expected H, got G"), "{ns}: {errors:#?}");
    }
}

fn written_domain(ns: &str, member: &str) -> String {
    format!(
        r#"
namespace test.rio.{ns}
  import anthill.prelude.{{Int64}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}
  sort Code[T]
    operation code() -> Int64 = 1
  end
  sort Shape
{member}
    provides SortDomainFill[Shape] where
      rule fill(circle(r: 1)) :- true
    end
    provides SortDomain[Shape] where
      rule check(circle(r: 1), ?rest, ?rest) :- true
    end
  end
  sort Circle
    entity circle(r: Int64)
    provides Shape
  end
  operation f(x: Shape) -> Int64 = 1
  operation g() -> Int64 = f(circle(r: 1))
  rule anyShape(?s: Shape) :- true
end
"#
    )
}

/// A SORT WITH NO CONSTRUCTORS THAT WRITES ITS OWN `SortDomain` — `SortDomain` declares rules, so
/// the provision is one at the sort itself, and counts as any other
/// (`typing::row_provides_at_itself`; no exception for it). With nothing else declared, the
/// sort's values come from that provision alone: it has its providers' values, and a domain
/// (`typing::own_values_by_a_provision_alone`), the one it writes: `anyShape` gives the one value
/// that the `fill` gives. A sort that declares an operation or a rule beside it has no domain, so
/// the written one is refused at load.
///
/// THE LAST TWO ROWS are a sort that provides a spec of operations at itself beside its domain.
/// With nothing else declared, it has its domain as the first row has. With a rule of its own it
/// has none, a rule counting as an operation there too.
///
/// The two rows of a sort with a rule and no operation (`domrule`, `domselfrule`) FAIL with the
/// rule not read where a sort's values come from a provision alone: each program loads. Every
/// other row passes under each back-out of this file, by design. MEASURED 2026-12-28 with
/// `SortDomain` left out of the provisions that count, a special case since taken out: the
/// whole core suite answered the same, these rows too.
#[test]
fn a_sort_with_no_constructors_that_writes_its_own_sortdomain() {
    let src = written_domain("domfree", "");
    assert_eq!(definite_rows(&src, "test.rio.domfree.anyShape"), ["circle(r: 1)"]);
    let mut interp = interp_for(&src);
    assert_eq!(shown(&mut interp, "test.rio.domfree.g"), "1");
    for (ns, member) in [
        ("domop", "    operation code() -> Int64 = 1"),
        ("domrule", "    rule big(?n) :- ?n = 100"),
        ("domtyped", "    rule round(?s: Shape) :- false"),
        ("domselfrule", "    provides Code[Shape]\n    rule big(?n) :- ?n = 100"),
    ] {
        let errors = refused(&written_domain(ns, member));
        assert!(
            says(&errors, &format!("and `test.rio.{ns}.Shape` has no domain")),
            "{ns}: {errors:#?}"
        );
    }
    let src = written_domain("domself", "    provides Code[Shape]");
    assert_eq!(definite_rows(&src, "test.rio.domself.anyShape"), ["circle(r: 1)"]);
}

// ── A spec that declares a rule is no marker (decided 2026-12-28) ────────────────────

fn rule_body_goal(ns: &str, spec: &str) -> String {
    format!(
        r#"
namespace test.rio.{ns}
  import anthill.prelude.{{Int64}}
  sort Spec
    sort T = ?
{spec}
  end
  sort Holder
    sort U = ?
    requires Spec[T = U]
    operation get(x: U) -> Int64 = 1
  end
  rule names[B](?x: B, ?n) :- ?n <=> Holder.get(?x)
  rule one(?n) :- names(7, ?n)
end
"#
    )
}

/// A SPEC THAT DECLARES A RULE IS NO MARKER (decided with the user 2026-12-28; kernel-language
/// §8.7: a marker spec is "one declaring no operations at all", and a rule is an operation). A
/// goal of a rule body whose requirement stands at a type that nothing in the rule gives is
/// refused at load where the required spec declares a rule, as where it declares an operation.
///
/// The rule's row FAILS with a spec of rules read as a marker (`typing::spec_is_a_marker` reading
/// `operation`s alone): the program loads, and `one(?n)` gives one conditional answer with no
/// value. The operation's row passes either way, by design: it is the refusal the rule's row is
/// held to. So does the last row, a spec that declares nothing: it is a marker still, the
/// program loads, and its answer is the conditional one.
#[test]
fn a_spec_that_declares_a_rule_is_no_marker() {
    const UNCONSTRAINED: &str = "is unconstrained at this call site; this is a RULE-body goal";
    for (ns, spec) in [("markrule", "    rule pick(?x)"), ("markop", "    operation shown(x: T) -> Int64")] {
        let errors = refused(&rule_body_goal(ns, spec));
        assert!(says(&errors, &format!("element `T = test.rio.{ns}.Holder.U` {UNCONSTRAINED}")), "{ns}: {errors:#?}");
    }
    let mut kb = load_kb_with(&rule_body_goal("marknone", ""));
    let rows = shown_rows(&mut kb, "test.rio.marknone.one");
    assert_eq!(rows.len(), 1, "{rows:?}");
    assert!(!rows[0].1, "a marker's requirement is left open, and the answer is conditional: {rows:?}");
}

// ── A call into a sort one of whose rules has no body (decided 2026-12-28) ───────────

fn static_call(ns: &str, member: &str, van: &str) -> String {
    format!(
        r#"
namespace test.rio.{ns}
  import anthill.prelude.{{Int64}}
  sort Pick[T]
{member}
    operation one() -> Int64 = 1
  end
  sort Van
    entity van
{van}
  end
  operation f() -> Int64 = Pick[T = Van].one()
end
"#
    )
}

/// A RULE WITH NO BODY COUNTS AS AN OPERATION WITH NO BODY, AT A CALL TOO (decided with the user
/// 2026-12-28). A call of another operation of a sort that declares a rule with no body, at a
/// type where no sort provides it, is refused at load, as the same call is where the sort
/// declares an operation with no body: calling into the sort says that the type provides it.
///
/// The rule's row FAILS with the rule not counted (`typing::spec_has_an_abstract_member` reading
/// `operation`s alone): the program loads and `f()` is 1. The operation's row passes either way,
/// by design: it is the refusal the rule's row is held to. So do the two last rows: a sort
/// whose rule has a body has nothing left for a provider to write, and its operation runs at any
/// type; and where `Van` provides the sort, the call runs.
#[test]
fn a_call_into_a_sort_whose_rule_has_no_body_owes_a_provider() {
    for (ns, member) in [("callrule", "    rule pick(?x)"), ("callop", "    operation show(x: T) -> Int64")] {
        let errors = refused(&static_call(ns, member, ""));
        assert!(
            says(&errors, &format!("`test.rio.{ns}.Van` provides no `test.rio.{ns}.Pick`")),
            "{ns}: {errors:#?}"
        );
    }
    let mut interp = interp_for(&static_call("callbody", "    rule pick(1) :- true", ""));
    assert_eq!(shown(&mut interp, "test.rio.callbody.f"), "1");
    let provided = "    provides Pick[Van] where\n      rule pick(van) :- true\n    end";
    let mut interp = interp_for(&static_call("callprovided", "    rule pick(?x)", provided));
    assert_eq!(shown(&mut interp, "test.rio.callprovided.f"), "1");
}

// ── The rules of a spec that a sort provides are not the sort's own ───────────────────

/// `Mid` provides `Base` for its type parameter (a conversion) and has an operation with a body;
/// `Van` provides `Base`. `member` is what `Base` declares, and `van` what `Van` writes for it.
fn through_a_conversion(ns: &str, member: &str, van: &str) -> String {
    format!(
        r#"
namespace test.rio.{ns}
  import anthill.prelude.{{Int64}}
  import anthill.realization.runtime.Dictionary
  sort Base[T]
{member}
  end
  sort Mid[T]
    provides Base[T]
    operation two() -> Int64 = 2
  end
  sort Van
    entity van
{van}
  end
  operation f() -> Int64 = Mid[Van].two()
  operation d() -> Mid[Van] = Dictionary.instance[Mid[Van]]()
end
"#
    )
}

/// A RULE WITH NO BODY IS A MEMBER OF THE SORT THAT DECLARES IT, AND OF NO SORT THAT PROVIDES
/// THAT SORT — as an operation with no body is (`operations_of_sort` gives a sort its own). `Mid`
/// provides `Base` for its type parameter; `Base` declares a rule with no body; `Van` provides
/// `Base` and writes the rule. Nothing provides `Mid`, every member of its own has a body, and so
/// it is its own provider at `Van`: `Mid[Van].two()` gives 2, and `Dictionary.instance[Mid[Van]]()`
/// is `Mid`'s dictionary with `Van`'s inside. The provider of `Base` answers the rule.
///
/// The rule's row FAILS with the rules of the provided specs read as the sort's own
/// (`load::spec_rule_members` in place of `typing::sort_declares_a_rule_with_no_clause` and
/// `typing::first_rule_with_no_clause`): `f` is refused, "`Van` provides no `Mid`", and `d`, "no
/// impl provides test.rio.midrule.Mid". MEASURED 2026-12-28, on the build that had it so. The
/// operation's row and the row of a `Base` that declares nothing pass either way, by design:
/// they are the answers the rule's row is held to.
#[test]
fn a_rule_with_no_body_of_a_provided_spec_is_not_the_sorts_own() {
    let van_rule = "    provides Base[Van] where\n      rule pick(van) :- true\n    end";
    let van_op = "    provides Base[Van]\n    operation show(x: Van) -> Int64 = 7";
    for (ns, member, van, dictionary) in [
        ("midrule", "    rule pick(?x)", van_rule, "Dictionary(Dictionary(impl: Van), impl: Mid, ops: (_1: (two, two)))"),
        (
            "midop",
            "    operation show(x: T) -> Int64",
            van_op,
            "Dictionary(Dictionary(impl: Van, ops: (_1: (show, show))), impl: Mid, ops: (_1: (two, two)))",
        ),
        ("midnone", "", "    provides Base[Van]", "Dictionary(Dictionary(impl: Van), impl: Mid, ops: (_1: (two, two)))"),
    ] {
        let mut interp = interp_for(&through_a_conversion(ns, member, van));
        assert_eq!(shown(&mut interp, &format!("test.rio.{ns}.f")), "2", "{ns}");
        assert_eq!(shown(&mut interp, &format!("test.rio.{ns}.d")), dictionary, "{ns}");
    }
}
