//! WI-20261127-V69PS S3.1 (proposal 077 §5.1, §5.3, question 5; with WI-20261127-DAPCN, the plan
//! `docs/design/077-s3-domains-by-head-and-typed-facts.md`) — ONE DOMAIN PER CARRIER, READ ON EVERY
//! PATH. Every sort with a domain has its `SortDomain` row (and had a `Fillable` one, until
//! `Fillable` was removed, 2026-12-19), whatever the program
//! asks (decided 2026-12-02: eagerly; `wi_5g28a_sort_domain_test::every_sort_with_a_domain_gets_its_rows`).
//! A `SortDomain` is written on its carrier, and one written at another sort's type is refused. A
//! rule's guard `SortDomain[T = A]` is built at load where a goal's bracket fixes `A`; a spec's rule
//! member at a concrete bracket, `SortDomainFill[T = Colour].fill(?x)`, reads the dictionary built at
//! load.
//!
//! BACK-OUTS, each measured at the rows its doc names (2026-12-03):
//!  * [W] the witness refusal (`typing::sort_domain_off_its_carrier` answering `None`).
//!  * [G] the demand gate put back (`sort_domain_derive::run` deriving no row where no written
//!    requirement names `SortDomain` or `Fillable`).
//!  * [T] the clause typing reading a goal's bracket on its unguarded parameters alone
//!    (`relation::rule_goal_columns_at_goal`), as before S3.1.
//!  * [M] the concrete member goals not lowered (`block_members::lower_concrete_member_goals`
//!    lowering nothing). [M+] that, and the routing's bracket check reading them as S2 did
//!    (`rule_goal_routes::refuse_unread_brackets`, its `members_lowered` flag false).
//!
//! For a while the routing also skipped its refusals for a slot the goal's bracket built — the
//! second refusal of `declaredSD`, below. MEASURED: with [T] in place that skip failed no row, so
//! it is gone. The routing reads the argument at the type the clause typing gave it, which is the
//! bracket's.

use anthill_core::kb::KnowledgeBase;

const S3: &str = "v69ps.s3";

const PROGRAM: &str = "
namespace v69ps.s3
  import anthill.prelude.{Int64, Error, EmptyStream, List}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
    entity blue
    provides SortDomainFill[T = Colour] where
      rule fill(red) :- true
    end
  end
  sort Hue
    entity cyan
    entity magenta
    entity yellow
  end
  sort Box[T]
    entity nobox
    entity box(v: T)
  end
  sort Pick
    sort T = ?
    rule pick(?x)
  end
  sort Letter
    entity a
    entity b
    provides Pick[T = Letter] where
      rule pick(b) :- true
    end
  end
  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
  end
  rule viaColumn(?x: Colour) :- true
  rule viaMember(?x) :- SortDomainFill[T = Colour].fill(?x)
  rule viaBox(?b: Box[T = Colour]) :- true
  rule viaBoxMember(?b) :- SortDomainFill[T = Box[T = Colour]].fill(?b)
  rule viaTuple(?p: (a: Colour, b: Colour)) :- true
  rule viaTupleMember(?p) :- SortDomainFill[T = (a: Colour, b: Colour)].fill(?p)
  rule viaList(?l: List[T = Colour]) :- ?l <=> [?]
  rule hueMember(?x) :- SortDomainFill[T = Hue].fill(?x)
  rule notCyan(?x) :- SortDomainFill[T = Hue].fill(?x), not(SortDomainFill[T = Hue].fill(?x), ?x <=> cyan())
  rule picked(?x) :- Pick[T = Letter].pick(?x)
  sort Driver
    operation countAt[X]() -> Int64 effects {Error} requires SortDomain[T = X] =
      Wrap[T = X].el.takeN(10).length()
    operation colours() -> Int64 effects {Error} = countAt[X = Colour]()
    operation hues() -> Int64 effects {Error} = countAt[X = Hue]()
  end
end
";

const S3G: &str = "v69ps.s3g";

/// 077's row 2 on its own: `Colour`'s block, `Hue`'s derived domain, and a rule whose guard reads
/// them. Nothing here states a requirement of `SortDomain`. The demand gate counted only a
/// written requirement, and a rule's guard is not one.
const GUARD_PROGRAM: &str = "
namespace v69ps.s3g
  import anthill.prelude.{List}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
    entity blue
    provides SortDomainFill[T = Colour] where
      rule fill(red) :- true
    end
  end
  sort Hue
    entity cyan
    entity magenta
    entity yellow
  end
  rule declaredSD[A](?w: List[T = A]) :- SortDomainFill[T = A], ?w <=> [?x], SortDomainFill.fill(?x)
  rule viaGuard(?w: List[Colour]) :- declaredSD[A = Colour](?w)
  rule hueGuard(?w: List[Hue]) :- declaredSD[A = Hue](?w)
end
";

/// The definite answers of the unary relation `<ns>.<name>`, as printed, in order, its names
/// local. The goal is built by hand, so no load types it.
fn shown(kb: &mut KnowledgeBase, ns: &str, name: &str) -> Vec<String> {
    let qn = format!("{ns}.{name}");
    crate::common::query_unary(kb, &qn)
        .iter()
        .map(|(v, definite)| {
            assert!(*definite, "{qn}: definite");
            let printed = anthill_core::persistence::print::TermPrinter::new(kb).print_value(v);
            ["v69ps.s3g.", "v69ps.s3.", "Colour.", "Hue.", "Letter.", "Box."]
                .iter()
                .fold(printed, |s, p| s.replace(p, ""))
        })
        .collect()
}

/// How many answers the query `pattern` has, typed as a written query is (`common::query_goals`,
/// the CLI's reading): a goal that leaves a column of its relation open is refused there.
fn typed_count(kb: &mut KnowledgeBase, pattern: &str) -> usize {
    let goals = crate::common::query_goals(kb, &[pattern]);
    kb.resolve_typed(&goals, &anthill_core::kb::resolve::ResolveConfig::default()).len()
}

/// What `v69ps.s3.Driver.<entry>()` answers, as an `Int64`.
fn int(entry: &str) -> i64 {
    let mut interp = crate::common::interp_for(PROGRAM);
    let qn = format!("{S3}.Driver.{entry}");
    match interp.call(&qn, &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Ok(anthill_core::eval::Value::Int(n)) => n,
        other => panic!("{qn}: expected an Int64, got {other:?}"),
    }
}

/// 077's problem row 1, as S3.1 leaves it: a domain written on its carrier — `Colour`'s block,
/// `red` alone — answers ONE COUNT ON EVERY PATH. The paths: a typed column, a requirement's
/// dictionary (`countAt[X = Colour]`), the rule member at a concrete bracket, an element of a
/// derived domain (`Box[T = Colour]`, through a typed column and through the member), a tuple's
/// component (the same two), and a list's element. A rule's guard is the next row's. The witness
/// that answered 1, 3 or none on three paths before is refused
/// ([`a_sort_domain_written_off_its_carrier_is_refused`]). FAILS under [M]: `viaMember` loads
/// and answers nothing. Under [M+] the load is refused, each member goal "a sort's type bracket
/// on `anthill.reflect.Fillable.fill` in a rule body is not read". Passes under [G] by design,
/// because `countAt`'s written requirement opens the gate. Passes under [T] by design, because
/// no guard is read here.
#[test]
fn a_domain_written_on_its_carrier_answers_one_count_on_every_path() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    assert_eq!(shown(&mut kb, S3, "viaColumn"), ["red"]);
    assert_eq!(int("colours"), 1, "through `countAt`'s requirement");
    assert_eq!(shown(&mut kb, S3, "viaMember"), ["red"]);
    assert_eq!(shown(&mut kb, S3, "viaBox"), ["nobox", "box(v: red)"]);
    assert_eq!(shown(&mut kb, S3, "viaBoxMember"), ["nobox", "box(v: red)"]);
    assert_eq!(shown(&mut kb, S3, "viaTuple"), ["(a: red, b: red)"]);
    assert_eq!(shown(&mut kb, S3, "viaTupleMember"), ["(a: red, b: red)"]);
    assert_eq!(shown(&mut kb, S3, "viaList"), ["[red]"]);
}

/// 077's problem row 2. `rule declaredSD[A](?w: List[T = A]) :- SortDomain[T = A], …`, cited as
/// `declaredSD[A = Colour](?w)` from a rule body, LOADS. Its guard's dictionary is built at load,
/// from `Colour`'s block or from `Hue`'s derived row, and it answers: `[red]`, and the three hues.
/// A typed query, the CLI's reading, answers the same counts. MEASURED on 56e9873fc, refused
/// twice: first "no impl provides `SortDomain`" (the demand gate, which counted no rule's guard),
/// then "a requirement of `SortDomain` the clause declares … A call at a concrete type needs no
/// requirement". The clause typing read the goal's bracket on unguarded parameters alone, so the
/// citing clause's column stayed `List[T = ?A]`, and the routing found the guard's type open.
/// FAILS under [G]: the load is refused at `hueGuard`, "no impl provides `SortDomain`"
/// (`Colour`'s block is a written row, so `viaGuard` alone would load). FAILS under [T]: the load
/// is refused at `viaGuard`, "a requirement of `SortDomain` the clause declares … the clause
/// declares none", the second refusal above. The form 077 wrote, `?w <=> [?]` with no `fill`,
/// fills its typed column through the citation's dictionary. That is S3.3's (the plan).
#[test]
fn a_rules_guard_is_built_where_its_goal_fixes_the_type() {
    let mut kb = crate::common::load_kb_with(GUARD_PROGRAM);
    assert_eq!(shown(&mut kb, S3G, "viaGuard"), ["[red]"]);
    assert_eq!(shown(&mut kb, S3G, "hueGuard"), ["[cyan]", "[magenta]", "[yellow]"]);
    assert_eq!(typed_count(&mut kb, &format!("{S3G}.viaGuard(?w)")), 1);
    assert_eq!(typed_count(&mut kb, &format!("{S3G}.hueGuard(?w)")), 3);
}

/// A spec's rule member at a CONCRETE bracket reads the dictionary built at load. `SortDomainFill[T =
/// Hue].fill(?x)` reads the derived domain, `Pick[T = Letter].pick(?x)` reads `Letter`'s block,
/// and a goal under `not` reads it too. S2 refused every such goal ("a sort's type bracket … is
/// not read"). Beside them, `countAt[X = Hue]` reads the same three through the requirement.
/// FAILS under [M]: `hueMember` loads and answers nothing. Under [M+] the load is refused, as S2
/// refused it.
#[test]
fn a_member_goal_at_a_concrete_bracket_reads_its_dictionary() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    assert_eq!(shown(&mut kb, S3, "hueMember"), ["cyan", "magenta", "yellow"]);
    assert_eq!(int("hues"), 3);
    assert_eq!(shown(&mut kb, S3, "notCyan"), ["magenta", "yellow"]);
    assert_eq!(shown(&mut kb, S3, "picked"), ["b"]);
}

/// `body` in a namespace holding `Colour` (no block), `Box` and the spec `Pick`.
fn program(body: &str) -> String {
    format!(
        "namespace v69ps.s3w
  import anthill.prelude.{{Int64}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}
  sort Colour
    entity red
    entity green
  end
  sort Box[T]
    entity nobox
    entity box(v: T)
  end
  sort Pick
    sort T = ?
    rule pick(?x)
  end
{body}end
"
    )
}

/// 077 question 5: a `SortDomain` is written on its carrier, the sort the type is. One written at
/// another sort's type — a witness — is refused at load, naming its writer, with ONE error each.
/// The five forms: a plain witness (077's row 1, `W`'s written `domain`); one with a `where` block
/// (the block says nothing of its own); a sort writing its parameter's domain; one writing another
/// sort's application; and a conditional one. The same provisions written on their carriers load.
/// That is the control, and it passes either way by design. FAILS under [W], measured per form:
/// the plain witness and the one with a block load clean. The other three are refused for what
/// the witness breaks elsewhere, and no error names the witness: the dictionary's two layouts
/// disagree (`WI-20260925-SHED7`), and for the parameter's domain two resolutions are cyclic as
/// well.
#[test]
fn a_sort_domain_written_off_its_carrier_is_refused() {
    let forms = [
        (
            "  sort W\n    entity w\n    provides SortDomain[T = Colour]\n    rule domain(?x) :- ?x <=> red()\n  end\n",
            "Colour",
        ),
        (
            "  sort W\n    entity w\n    provides SortDomainFill[T = Colour] where\n      rule fill(red) :- true\n    end\n  end\n",
            "Colour",
        ),
        ("  sort W[A]\n    entity w(v: A)\n    provides SortDomain[T = A]\n  end\n", "A"),
        ("  sort W\n    entity w\n    provides SortDomain[T = Box[T = Colour]]\n  end\n", "Box[T = Colour]"),
        (
            "  sort W[A]\n    entity w(v: A)\n    provides SortDomain[T = Box[T = A]] :- SortDomain[T = A]\n  end\n",
            "Box[T = A]",
        ),
    ];
    let got: Vec<Vec<String>> = forms.iter().map(|(body, _)| crate::common::load_errors_of(&program(body))).collect();
    let counts: Vec<usize> = got.iter().map(Vec::len).collect();
    assert_eq!(counts, [1; 5], "one refusal each, in the order written: {got:#?}");
    for (&(body, at), errs) in forms.iter().zip(&got) {
        // The refusal names the spec the clause writes (proposal 077.1).
        let spec = if body.contains("provides SortDomainFill") { "SortDomainFill" } else { "SortDomain" };
        let said = format!(
            "'v69ps.s3w.W' writes `provides anthill.reflect.{spec}[T = {at}]`, but a `{spec}` \
             is written only on its carrier"
        );
        assert!(errs[0].contains(&said), "{body}: expected `{said}` in {errs:#?}");
    }
    // An arrow is no sort, so it is told no sort to write its domain in. FAILS with the arrow read
    // as any other type (measured: the carrier sentence; found by S3.1's review).
    let arrow = crate::common::load_errors_of(&program(
        "  sort W\n    entity w\n    provides SortDomain[T = (Int64) -> Int64]\n  end\n",
    ));
    crate::common::assert_refused_naming(&arrow, &["an arrow type is no sort"], "the arrow");
    assert_eq!(arrow.len(), 1, "one refusal: {arrow:#?}");
    for body in [
        "  sort C\n    entity c\n    provides SortDomain[T = C]\n  end\n",
        "  sort C\n    entity c\n    provides SortDomainFill[T = C] where\n      rule fill(c) :- true\n    end\n  end\n",
        "  sort P[A]\n    entity p(v: A)\n    provides SortDomain[T = P[A = A]] :- SortDomain[T = A]\n  end\n",
    ] {
        assert_eq!(crate::common::load_errors_of(&program(body)), Vec::<String>::new(), "{body}");
    }
}

/// A member goal at a concrete bracket where the provisions build no dictionary is refused at
/// load, ONE error, located at the goal: `Pick` at `Colour`, which provides none. FAILS under [M]:
/// it loads clean (measured). Under [M+] it is refused as an unread bracket, with no word of why.
/// The second form, `fill` under `Fillable` ("not dispatched yet"), went with `Fillable`
/// (2026-12-19): the name is declared nowhere since.
#[test]
fn a_member_goal_at_a_bracket_nothing_provides_is_refused() {
    let forms = [
        (
            "  rule noPick(?x) :- Pick[T = Colour].pick(?x)\n",
            "a `Pick` the provisions build at the goal's bracket, `Pick[T = Colour]`, got no provider answers",
        ),
    ];
    let got: Vec<Vec<String>> = forms.iter().map(|(body, _)| crate::common::load_errors_of(&program(body))).collect();
    let counts: Vec<usize> = got.iter().map(Vec::len).collect();
    assert_eq!(counts, [1; 1], "one refusal each, in the order written: {got:#?}");
    for (&(body, said), errs) in forms.iter().zip(&got) {
        crate::common::assert_refused_naming(errs, &[said], body);
    }
}

/// A block written on its carrier through an ALIAS of it — `provides SortDomain[T = Hue]` in
/// `Colour`, `sort Hue = Colour` — is the carrier's domain: `red` alone. The block's check and the
/// provision's read the alias alike, since a witness's block is dropped in silence and only its
/// provision is refused. FOUND by S3.1's review. FAILS with the block's check reading the name as
/// written (`Loader::block_refusal` without `alias_head`), measured: a clean load, the block
/// dropped, the column answering `red` and `green`.
#[test]
fn a_block_written_through_an_alias_of_its_carrier_is_its_domain() {
    let src = "namespace v69ps.alias
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Hue = Colour
  sort Colour
    entity red
    entity green
    provides SortDomainFill[T = Hue] where
      rule fill(red) :- true
    end
  end
  rule viaColumn(?x: Colour) :- true
end
";
    let mut kb = crate::common::load_kb_with(src);
    assert_eq!(shown(&mut kb, "v69ps.alias", "viaColumn"), ["red"]);
}
