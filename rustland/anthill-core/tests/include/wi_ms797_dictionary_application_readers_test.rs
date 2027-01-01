//! WI-20261025-MS797 — THE READERS OF A DICTIONARY'S APPLICATION THAT WI-20261122-CXR5B LEFT OUT.
//!
//! CXR5B gave a dictionary whose provider provides its spec at more than one application the one
//! it is for (`Dictionary(impl: W, at: SortView(Tag, T: Foo))`), and eval's dispatch read it.
//! Three readers still asked the provider alone, MEASURED at 1c565dd38 (the third found by
//! /code-review):
//!
//! | reader | program | was | now |
//! |---|---|---|---|
//! | the typer's default pin (`defaulted_call_target`) | `Tag.tag(bar)`, the default reading the instance | `var_ref(__req_self) unbound`; `operation has no body: Tag.k` | 103 |
//! | the SLD crossing (`dictionary_dispatch_target`) | `via(foo(), ?r)` / `via(bar(), ?r)` through `Desc[T = A]` | a non-definite residual, at both | 7 / 1; 7 / 8 |
//! | the resolver's bridge (`classified_entry`) | `Tag.tag(bar, ?v)` in a rule body | a non-definite residual | 103 |
//!
//! and a clause dictionary whose provider supplies an operation twice, which the crossing also
//! left unreduced, is refused at load where the goal builds it (`fetch_at_goal`), as an
//! operation's call building one is (WI-20261025-7K84M).
//!
//! BACK-OUTS, MEASURED each alone over this file and `wi1040_require_clause_dictionary_test` on
//! a temporary binary:
//!
//!  * B1 — `defaulted_call_target` asking whether the dictionary answers with no application;
//!  * B2 — `dictionary_dispatch_target` resolving at the dictionary's `impl` alone;
//!  * B3 — `fetch_at_goal` building the dictionary without asking the instance for a tie;
//!  * B4 — the resolver's `classified_entry` asking the classified dictionary's provider alone;
//!  * B5 — the typer's dispatch arm (`through_spec_op`) asking the provider alone. It fails no
//!    row: no program was found that reaches that arm at a provider supplying apart (a static
//!    operation with a body has no supplier at any application, WI-20261105-CBRD2). It asks the
//!    defaulted arm's question so that the two cannot disagree.
//!  * B6 — `CallClass::sibling_through_dictionary` asking the provider alone (the fourth reader,
//!    found by an independent review of `docs/design/operation-call-model.md` after delivery).
//!
//! | row | fails under |
//! |---|---|
//! | `a_default_called_by_name_reads_the_instance_at_its_application` | B1 |
//! | `a_default_called_by_name_in_a_rule_body_reads_the_instance_at_its_application` | B1 B4 |
//! | `a_clause_dictionary_dispatches_at_the_application_it_carries` | B2 |
//! | `a_clause_dictionary_whose_provider_supplies_twice_is_refused_where_the_goal_builds_it` | B3 |
//! | `a_clause_dictionary_is_refused_whichever_operation_the_clause_dispatches` | B3 |
//! | `wi1040…::a_two_supplier_carrier_has_no_reading_through_the_dictionary_either` | B3 |
//! | `a_contract_reads_neq_through_the_application_its_dictionary_is_for` | B6 |
//! | `a_provider_at_one_application_answers_through_a_clause` | — (control) |
//!
//! PASS EITHER WAY BY DESIGN: the control, and the calls through an operation's `requires`
//! asserted beside each row, which eval answered since CXR5B — the answers the change must
//! agree with.

use anthill_core::eval::{HostValue, Interpreter, Value};

fn int(interp: &mut Interpreter, entry: &str) -> Result<i64, String> {
    match interp.call(entry, &HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Int(n)) => Ok(n),
        other => Err(format!("{other:?}")),
    }
}

/// `Tag` with a default `tag` written over `sibling`, and `WT` providing `Tag` at `Foo` — binding
/// `tag` there — and at `Bar`, where it binds `sibling` alone and so the default is `tag`.
fn default_program(ns: &str, sibling_decl: &str, default_body: &str, binds: (&str, &str)) -> String {
    let (at_foo, at_bar) = binds;
    format!(
        r#"namespace {ns}
  import anthill.prelude.Int64
  sort Foo
    entity foo
  end
  sort Bar
    entity bar
  end
  sort Tag
    sort T = ?
    {sibling_decl}
    operation tag(x: T) -> Int64 = {default_body}
  end
  sort WT
    provides Tag[T = Foo, tag = WT.tagFoo, {at_foo}]
    provides Tag[T = Bar, {at_bar}]
    operation tagFoo(x: Foo) -> Int64 = 1
    operation siblingFoo(x: Foo) -> Int64 = 2
    operation siblingBar(x: Bar) -> Int64 = 3
    operation kFoo() -> Int64 = 2
    operation kBar() -> Int64 = 3
  end
  operation viaReq[X](x: X) -> Int64 requires Tag[T = X] = Tag.tag(x)
  operation byNameBar() -> Int64 = Tag.tag(bar)
  operation byNameFoo() -> Int64 = Tag.tag(foo)
  operation viaBar() -> Int64 = viaReq(bar)
  rule byNameBarInRule(?v: Int64) :- Tag.tag(bar, ?v)
end
"#
    )
}

/// The two shapes of the default's read of the instance: a sibling that receives the carrier,
/// and one that receives nothing, which only the instance answers.
const DEFAULT_SHAPES: [(&str, &str, &str, (&str, &str)); 2] = [
    (
        "receiving",
        "operation sibling(x: T) -> Int64",
        "Tag.sibling(x) + 100",
        ("sibling = WT.siblingFoo", "sibling = WT.siblingBar"),
    ),
    (
        "receiverless",
        "operation k() -> Int64",
        "Tag.k[T = T]() + 100",
        ("k = WT.kFoo", "k = WT.kBar"),
    ),
];

/// THE TYPER'S DEFAULT PIN. A call by name at the application that supplies nothing pins the
/// default, and enters it with the instance's dictionary where eval, dispatching through that
/// dictionary, answers it — which, its application carried, it does. The default reads the
/// instance: through a sibling that receives the carrier, and through one that receives nothing,
/// which only the instance answers. FAILS under B1: the default was entered with no dictionary,
/// and `byNameBar` raised `var_ref(__req_self) unbound in requirement position` and `operation has
/// no body: Tag.k` — where `viaBar`, the same call through a `requires`, answered 103.
#[test]
fn a_default_called_by_name_reads_the_instance_at_its_application() {
    for (shape, sibling_decl, default_body, binds) in DEFAULT_SHAPES {
        let ns = format!("test.wims797.pin.{shape}");
        let mut interp = crate::common::interp_for(&default_program(&ns, sibling_decl, default_body, binds));
        let answers: Vec<Result<i64, String>> = ["byNameBar", "viaBar", "byNameFoo"]
            .iter()
            .map(|entry| int(&mut interp, &format!("{ns}.{entry}")))
            .collect();
        assert_eq!(answers, vec![Ok(103), Ok(103), Ok(1)], "{shape}");
    }
}

/// THE SAME CALL IN A RULE BODY, `Tag.tag(bar, ?v)`: the typer classifies it with the instance's
/// dictionary, and the resolver's bridge enters the default through that dictionary where its
/// own question — which member does the dictionary give — answers the default; asked at the
/// application the dictionary carries, it does. FAILS under B4: asked at `WT` alone it was
/// refused, the call was left to the argument-derived path, and the goal answered a non-definite
/// residual (found by /code-review). FAILS under B1 too: handed no dictionary by the typer, the
/// call is not classified with one.
#[test]
fn a_default_called_by_name_in_a_rule_body_reads_the_instance_at_its_application() {
    for (shape, sibling_decl, default_body, binds) in DEFAULT_SHAPES {
        let ns = format!("test.wims797.rule.{shape}");
        let mut kb = crate::common::load_kb_with(&default_program(&ns, sibling_decl, default_body, binds));
        let got: Vec<Result<i64, String>> = crate::common::query_unary(&mut kb, &format!("{ns}.byNameBarInRule"))
            .into_iter()
            .map(|answer| match answer {
                (Value::Int(n), true) => Ok(n),
                (v, definite) => Err(format!("{v:?}, definite: {definite}")),
            })
            .collect();
        assert_eq!(got, vec![Ok(103)], "{shape}");
    }
}

/// `Desc` declared `decl`, a provider `W` writing `provs`, and the call made through a clause's
/// requirement: `via` dispatches `describe` through the dictionary its goal builds.
fn clause_program(ns: &str, decl: &str, provs: &str, goals: &[&str]) -> String {
    let goals: String = goals
        .iter()
        .map(|entity| format!("  rule answer_{entity}(?r: Int64) :- via({entity}(), ?r)\n"))
        .collect();
    format!(
        r#"namespace {ns}
  import anthill.prelude.Int64
  sort Foo
    entity foo
  end
  sort Bar
    entity bar
  end
  sort Desc
    sort T = ?
    {decl}
  end
  sort W
{provs}
  end
  rule via[A](?x: A, ?r: Int64) :- Desc[T = A], Desc.describe(?x, ?r)
{goals}end
"#
    )
}

/// Each goal's answers, a DEFINITE integer as itself and anything else — a residual — spelled out.
fn clause_answers(ns: &str, src: &str, goals: &[&str]) -> Vec<Vec<Result<i64, String>>> {
    let mut kb = crate::common::load_kb_with(src);
    goals
        .iter()
        .map(|entity| {
            crate::common::query_unary(&mut kb, &format!("{ns}.answer_{entity}"))
                .into_iter()
                .map(|answer| match answer {
                    (Value::Int(n), true) => Ok(n),
                    (v, definite) => Err(format!("{v:?}, definite: {definite}")),
                })
                .collect()
        })
        .collect()
}

/// THE SLD CROSSING. A provider supplying `describe` apart at `Foo` and `Bar` — a binding at one
/// and the default at the other, and a binding at each — is answered through a clause's
/// dictionary at the application the dictionary carries. FAILS under B2: the dispatch was
/// resolved at `W` alone, refused, and left the call unreduced, so each goal answered one
/// non-definite residual.
#[test]
fn a_clause_dictionary_dispatches_at_the_application_it_carries() {
    for (shape, decl, provs, want) in [
        (
            "default",
            "operation describe(x: T) -> Int64 = 1",
            "    provides Desc[T = Foo, describe = W.dFoo]\n    provides Desc[T = Bar]\n    \
             operation dFoo(x: Foo) -> Int64 = 7",
            [7, 1],
        ),
        (
            "apart",
            "operation describe(x: T) -> Int64",
            "    provides Desc[T = Foo, describe = W.dFoo]\n    provides Desc[T = Bar, describe = W.dBar]\n    \
             operation dFoo(x: Foo) -> Int64 = 7\n    operation dBar(x: Bar) -> Int64 = 8",
            [7, 8],
        ),
    ] {
        let ns = format!("test.wims797.clause.{shape}");
        let goals = ["foo", "bar"];
        let got = clause_answers(&ns, &clause_program(&ns, decl, provs, &goals), &goals);
        let want: Vec<Vec<Result<i64, String>>> = want.iter().map(|n| vec![Ok(*n)]).collect();
        assert_eq!(got, want, "{shape}");
    }
}

/// CONTROL: a provider at ONE application, whose dictionary carries none, answers through the
/// clause as before. Passes either way, by design.
#[test]
fn a_provider_at_one_application_answers_through_a_clause() {
    let ns = "test.wims797.clause.one";
    let provs = "    provides Desc[T = Foo, describe = W.dFoo]\n    operation dFoo(x: Foo) -> Int64 = 7";
    let goals = ["foo"];
    let got = clause_answers(ns, &clause_program(ns, "operation describe(x: T) -> Int64", provs, &goals), &goals);
    assert_eq!(got, vec![vec![Ok(7)]]);
}

/// TWO SUPPLIERS IN A CLAUSE'S DICTIONARY, of an operation with NO default — `W`'s own member and
/// its provision's binding at `Foo` — are refused at load where `answer_foo`'s goal builds the
/// dictionary, in the words an operation's call building it is refused in. The defaulted twin is
/// `wi1040…::a_two_supplier_carrier_has_no_reading_through_the_dictionary_either`. FAILS under
/// B3: the program loaded, and the goal answered a non-definite residual.
#[test]
fn a_clause_dictionary_whose_provider_supplies_twice_is_refused_where_the_goal_builds_it() {
    let ns = "test.wims797.clause.tie";
    let provs = "    provides Desc[T = Foo, describe = W.dFoo]\n    \
                 operation dFoo(x: Foo) -> Int64 = 7\n    operation describe(x: Foo) -> Int64 = 5";
    let src = clause_program(ns, "operation describe(x: T) -> Int64", provs, &["foo"]);
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&src),
        &[
            "answer_foo.body",
            &format!("ambiguous dispatch of `{ns}.Desc.describe` on carrier `{ns}.Foo`"),
            "in the dictionary this call builds for `Desc[T = Foo]`",
            &format!("supplying '{ns}.W.describe'"),
            &format!("supplying '{ns}.W.dFoo'"),
        ],
        "a clause's dictionary whose provider supplies `describe` twice",
    );
}

/// The same refusal where an OPERATION CITES the clause (WI-20261216-P0R3N): `n()`'s citation of
/// `via` at `Foo` passes `Desc[T = Foo]`'s dictionary, which is refused where the route builds it,
/// naming the tie. Found by /code-review: once a dictionary's operations were chosen where it is
/// built, a refused one made the citation's route answer nothing, and nothing said why.
/// MEASURED 2026-12-18: with `relation::supplier_tie_misfit` answering nothing, it loads clean.
#[test]
fn a_citations_dictionary_whose_provider_supplies_twice_is_refused() {
    let ns = "test.wims797.citation.tie";
    let provs = "    provides Desc[T = Foo, describe = W.dFoo]\n    \
                 operation dFoo(x: Foo) -> Int64 = 7\n    operation describe(x: Foo) -> Int64 = 5";
    let mut src = clause_program(ns, "operation describe(x: T) -> Int64", provs, &[]);
    // Before the namespace's own `end`, its last.
    let at = src.rfind("end\n").expect("the namespace ends");
    src.insert_str(
        at,
        "  import anthill.prelude.Error\n  operation n() -> Int64 effects {Error} = via(foo()).takeN(5).length()\n",
    );
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&src),
        &[
            &format!("ambiguous dispatch of `{ns}.Desc.describe` on carrier `{ns}.Foo`"),
            &format!("supplying '{ns}.W.describe'"),
            &format!("supplying '{ns}.W.dFoo'"),
        ],
        "a citation's dictionary whose provider supplies `describe` twice",
    );
}

/// THE DICTIONARY IS REFUSED, NOT THE OPERATION THE CLAUSE CALLS — the clause twin of
/// `wi_7k84m…::the_dictionary_is_refused_whichever_operation_its_callee_dispatches`. `via` calls
/// `tag`, which `W` supplies once at `Foo`, and `describe`, which it supplies twice, is no call
/// of it: a dictionary answers every operation of its spec, and the provider it names is chosen
/// where the goal builds it (WI-20261025-7K84M, decided with the user 2026-10-25). FAILS under B3:
/// the program loaded, and `answer_foo` answered `tag`'s 9.
#[test]
fn a_clause_dictionary_is_refused_whichever_operation_the_clause_dispatches() {
    let ns = "test.wims797.clause.unused";
    let decl = "operation describe(x: T) -> Int64\n    operation tag(x: T) -> Int64";
    let provs = "    provides Desc[T = Foo, describe = W.dFoo]\n    \
                 operation dFoo(x: Foo) -> Int64 = 7\n    operation describe(x: Foo) -> Int64 = 5\n    \
                 operation tag(x: Foo) -> Int64 = 9";
    let src = clause_program(ns, decl, provs, &["foo"]).replace("Desc.describe(?x, ?r)", "Desc.tag(?x, ?r)");
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&src),
        &[
            "answer_foo.body",
            &format!("ambiguous dispatch of `{ns}.Desc.describe` on carrier `{ns}.Foo`"),
        ],
        "a clause's dictionary whose provider supplies another of its operations twice",
    );
}

/// `Foo` and `Bar` with a function-typed field derive no `PartialEq` of their own, and `W` provides
/// it at both, binding `eq` apart: every `Foo` equal, no `Bar` equal. `wrap` states `ensures`
/// over its parameter.
fn neq_contract_program(ns: &str, both: bool, ensures: &str) -> String {
    let foo = if both { "    provides PartialEq[T = Foo, eq = W.eqFoo]\n" } else { "" };
    format!(
        r#"namespace {ns}
  import anthill.prelude.{{Int64, Bool, PartialEq}}
  sort Foo
    entity foo(n: Int64, f: (Int64) -> Int64)
  end
  sort Bar
    entity bar(n: Int64, f: (Int64) -> Int64)
  end
  sort W
{foo}    provides PartialEq[T = Bar, eq = W.eqBar]
    operation eqFoo(a: Foo, b: Foo) -> Bool = true
    operation eqBar(a: Bar, b: Bar) -> Bool = false
  end
  sort Box2
    entity box2(value: Bar)
    operation wrap(x: Bar) -> Box2
      ensures {ensures}
      = box2(value: x)
    proof wrap.ensures by derivation end
  end
end
"#
    )
}

/// THE RESOLVER READS `neq` AS `not(eq)` — its `eq` the member of the dictionary the `neq` was
/// entered with (`CallClass::sibling_through_dictionary`) — so a contract over a parameter is held
/// to `eq`'s verdicts: `ensures PartialEq.neq(x, x)` rests on the parameter, which the proof holds
/// opaque, and is undecided. At a provider supplying `eq` apart at two applications the reader asked
/// the provider alone, was `Refused`, and the resolver ran `neq`'s body as a function over the
/// eigenvariable: `W.eqBar` answered `false`, and the contract was DISCHARGED — proved for every
/// input on the strength of a member run on an opaque value. FAILS under B6. The provider at one
/// application is the control: undecided either way, by design. Ground goals of `neq` at the same
/// provider answer alike on both routes (the body run as a function reads the dictionary's `at`),
/// which is why only a proof shows it.
#[test]
fn a_contract_reads_neq_through_the_application_its_dictionary_is_for() {
    use anthill_core::kb::proof_verify::{verify_proofs, ProofVerdict};
    let verdict = |ns: &str, both: bool| {
        let mut kb = crate::common::load_kb_with(&neq_contract_program(ns, both, "PartialEq.neq(x, x)"));
        verify_proofs(&mut kb)
            .into_iter()
            .find(|r| r.rule_qn.ends_with("wrap.ensures"))
            .expect("the proof is reported")
            .verdict
    };
    for (ns, both) in [("test.wims797.contract.apart", true), ("test.wims797.contract.one", false)] {
        let v = verdict(ns, both);
        assert!(
            matches!(&v, ProofVerdict::Failed { reason } if reason.contains("could not be DECIDED")),
            "`neq(x, x)` rests on the parameter, at a provider at {} application(s): {v:?}",
            if both { "two" } else { "one" },
        );
    }
}
