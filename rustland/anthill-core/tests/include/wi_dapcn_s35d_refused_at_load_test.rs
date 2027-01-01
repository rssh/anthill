//! WI-20261127-DAPCN with WI-20261127-V69PS — 077 S3.5d: A TYPED COLUMN CITED AT A TYPE ITS CITER
//! HOLDS NO `SortDomain` AT IS REFUSED AT LOAD (proposal 060.1 §9 item 5, §8.23;
//! `docs/design/077-s3-domains-by-head-and-typed-facts.md`, "S3.5d — measured" and "S3.5d — built").
//!
//! A citation passes each typed column of its callee the `SortDomain` at the type it puts the
//! column at (S3.3, S3.5b). Where its citer holds none there, it passed nothing, and the callee's
//! fill read the type off the value. That read is what 060.1 §9 removes, and the citation is
//! refused at load now, naming the line to write:
//!
//!   * an OPERATION's citation at its own type parameter, at its sort's, or at a projection of
//!     its argument (`x.T`): "write `requires SortDomainFill[T = X]` on `op`", or "add `SortDomainFill[T =
//!     X]` to the `requires` of `op`" (`relation::CarriedMisfit::UnheldDomain`);
//!   * a RULE-BODY GOAL (`rule_goal_routes::UnheldGoal`), once a clause and type, cited or not, at:
//!     the type of a head column the clause leaves open, untyped or typed in a scope alone (write
//!     its type in the head); a type nothing in the clause fixes (write it in the goal's bracket,
//!     or give the argument a type). At its sort's parameter, which no column of the clause
//!     carries, it was refused too until 077 S3b.6b+: a rule takes the `SortDomain` there
//!     implicitly now, and each citation fills it (`wi_v69ps_s3b6p_implicit_domain_test`).
//!
//! A query's goal is not refused so: a query has no caller, and a type its goals leave open is
//! refused by its typing (S3.5c item 6). Nor is a goal the clause's own recursion passes its read
//! (`memW`), or one a bracket or a carried route reaches.
//!
//! Step 1 of the build reads a scope's goals in the clause's terms: a goal under `not`, `|` or a
//! quantifier passes what a committed goal at the same type would.
//!
//! A written requirement of another spec no longer answers a parameter's slot: the frame's screen
//! compared bindings alone, so `requires SortDomain[T = A]` covered `b`'s `WeakOrd[T = A]` slot in
//! `cite[A](b: Box[T = A])` (found rewriting 0rrqp for S3.5d).
//!
//! BACK-OUTS: the design doc's "S3.5d — built" has the table.

const PROGRAM: &str = r#"
namespace s35d
  import anthill.prelude.{Int64, String, List, Error, EmptyStream}
  import anthill.prelude.List.{cons}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Marker
    sort T = ?
  end
  sort Colour
    entity red
    entity green
    entity blue
    provides Marker[T = Colour]
  end
  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
    rule dom(?w: Wrap[T = T]) :- true
  end
  rule same(?x: List[T = ?t], ?res: List[T = ?t]) :- ?res <=> ?x
EXTRA
  sort Driver
OPS  end
end
"#;

/// `PROGRAM` with `extra` declarations beside it, and `ops` in its `Driver`.
fn program(extra: &str, ops: &str) -> String {
    PROGRAM.replace("EXTRA\n", extra).replace("OPS", ops)
}

/// What loading `src` refuses, asserted to be one refusal holding every one of `words`.
fn refused_once(src: &str, words: &[&str], label: &str) {
    let errs = crate::common::load_errors_of(src);
    assert_eq!(errs.len(), 1, "{label}: one refusal, got {errs:#?}");
    crate::common::assert_refused_naming(&errs, words, label);
}


/// AN OPERATION'S CITATION AT A TYPE IT HOLDS NO `SortDomain` AT IS REFUSED, naming the line to
/// write, and the line written answers through the domain the operation holds, reading nothing off
/// a value. At its own type parameter, with no `requires` (`countAt`) and with one (`markedAt`,
/// which holds `Marker` alone); at its sort's parameter (`Counted.count`); at a projection of its
/// argument (`firstOf`, `x.T`: each call sets it, as it sets a type parameter). Until S3.5d each
/// loaded and passed nothing, and the callee's fill read the type off the value (measured in the
/// design doc). FAILS with the operation refusal backed out: each loads.
#[test]
fn an_operations_citation_at_a_type_it_holds_no_domain_at_is_refused() {
    // (declarations, driver ops, the refusal's words, the requirement the repair writes at
    // `REQ`, the repair's answer)
    let cases: [(&str, &str, &[&str], &str, i64); 4] = [
        (
            "",
            "    operation countAt[X]() -> Int64 effects {Error} REQ= Wrap[T = X].el.takeN(5).length()\n    \
             operation run() -> Int64 effects {Error} = countAt[X = Colour]()\n",
            &[
                "`countAt` cites `s35d.Wrap.el` at its type parameter `X`, and holds no `SortDomainFill` there",
                "write `requires SortDomainFill[T = X]` on `countAt`",
            ],
            "requires SortDomainFill[T = X] ",
            3,
        ),
        (
            "",
            "    operation markedAt[X]() -> Int64 effects {Error} requires Marker[T = X]REQ =\n      \
             Wrap[T = X].el.takeN(5).length()\n    \
             operation run() -> Int64 effects {Error} = markedAt[X = Colour]()\n",
            &[
                "`markedAt` cites `s35d.Wrap.el` at its type parameter `X`, and holds no `SortDomainFill` there",
                "add `SortDomainFill[T = X]` to the `requires` of `markedAt`",
            ],
            ", SortDomainFill[T = X]",
            3,
        ),
        (
            "  sort Counted[T]\n    entity counted(v: T)\n    rule held(?b: Self) :- true\n    \
             operation count() -> Int64 effects {Error} REQ= held.takeN(5).length()\n  end\n",
            "    operation run() -> Int64 effects {Error} = Counted[T = Colour].count()\n",
            &[
                "`count` cites `s35d.Counted.held` at its sort's parameter `T`, and holds no `SortDomainFill` there",
                "write `requires SortDomainFill[T = T]` on `count`",
            ],
            "requires SortDomainFill[T = T] ",
            3,
        ),
        (
            "",
            "    operation firstOf(x: List, y: List) -> List[T = x.T] effects {Error, Error[EmptyStream]}REQ =\n      \
             same(x).head.res\n    \
             operation run() -> Int64 effects {Error, Error[EmptyStream]} = firstOf([red, green], [1]).length()\n",
            &[
                "`firstOf` cites `s35d.same` at `x.T`, a projection of its argument, and holds no `SortDomainFill` there",
                "write `requires SortDomainFill[T = x.T]` on `firstOf`",
            ],
            " requires SortDomainFill[T = x.T]",
            2,
        ),
    ];
    for (extra, ops, words, requirement, want) in cases {
        let label = words[0];
        refused_once(&program(&extra.replace("REQ", ""), &ops.replace("REQ", "")), words, label);
        let held = program(&extra.replace("REQ", requirement), &ops.replace("REQ", requirement));
        assert_eq!(crate::common::run_int64(&held, "s35d.Driver.run"), Ok(want), "{label}: the repair answers");
    }
}

/// A RULE-BODY GOAL AT A TYPE ITS CLAUSE HOLDS NO `SortDomain` AT IS REFUSED, ONCE A CLAUSE AND
/// TYPE, CITED OR NOT, naming the repair, and the repair answers. At an untyped head column
/// (`anyEl`); at a head column typed in a branch alone (`orEl`: each branch's goal types `?x` for
/// its branch, and two goals at one such type are one fault); at a type nothing in the clause
/// fixes (`some`). A citation of the refused clause adds no refusal of its own
/// (`goals_passing_nothing` skips the goal the routing refused). Until S3.5d each loaded: `anyEl`
/// read each value's type off the value. FAILS with the rule refusal backed out: each uncited
/// clause loads.
///
/// AT ITS SORT'S PARAMETER, which no column carries (`Pair.counted`), the goal was refused too,
/// from S3.5d until 077 S3b.6b+: "`counted` cites `s35d.Pair.dom` at its sort's parameter `T`,
/// which no column of `counted` carries". Since S3b.6b+ a rule takes the `SortDomain` there
/// implicitly (decided with the user 2026-12-12), and the clause loads as written, and answers
/// `Colour`'s three values at `Pair[T = Colour]`, as its repair with a column at `T` does. FAILS
/// under S3b.6b+'s [I] and [S] (`wi_v69ps_s3b6p_implicit_domain_test`): the refusal comes back.
#[test]
fn a_rule_goal_at_a_type_its_clause_holds_no_domain_at_is_refused_once() {
    // (the clause, a citation of it, the repair, the repair's driver, the refusal's words, the
    // repair's answer)
    let cases: [(&str, &str, &str, &str, &[&str], i64); 3] = [
        (
            "  rule anyEl(?x) :- Wrap.el(?x)\n",
            "    operation cited() -> Int64 effects {Error} = anyEl.takeN(5).length()\n",
            "  rule anyEl[A](?x: A) :- Wrap.el(?x)\n  rule colours(?x: Colour) :- anyEl[A = Colour](?x)\n",
            "    operation run() -> Int64 effects {Error} = colours.takeN(5).length()\n",
            &[
                "`anyEl` cites `s35d.Wrap.el` at the type of its column `?x`, which it leaves open",
                "write the type of `?x` in `anyEl`'s head",
            ],
            3,
        ),
        (
            "  rule orEl(?x) :- Wrap.el(?x) | false\n",
            "    operation cited() -> Int64 effects {Error} = orEl.takeN(5).length()\n",
            "  rule orEl(?x: Colour) :- Wrap.el(?x) | Wrap.el(?x)\n",
            "    operation run() -> Int64 effects {Error} = orEl.takeN(9).length()\n",
            &[
                "`orEl` cites `s35d.Wrap.el` at the type of its column `?x`, which it leaves open",
                "write the type of `?x` in `orEl`'s head",
            ],
            6,
        ),
        (
            "  rule some(1) :- Wrap.el(?x)\n",
            "    operation cited() -> Int64 effects {Error} = some.takeN(5).length()\n",
            "  rule some(1) :- Wrap[T = Colour].el(?x)\n",
            "    operation run() -> Int64 effects {Error} = some.takeN(5).length()\n",
            &[
                "`some` cites `s35d.Wrap.el` at a type nothing in it fixes, and holds no `SortDomainFill` there",
                "write the type in the goal's bracket",
            ],
            3,
        ),
    ];
    for (clause, cite, repaired, run, words, want) in cases {
        let label = words[0];
        refused_once(&program(clause, ""), words, label);
        refused_once(&program(clause, cite), words, &format!("{label}, cited"));
        assert_eq!(
            crate::common::run_int64(&program(repaired, run), "s35d.Driver.run"),
            Ok(want),
            "{label}: the repair answers",
        );
    }
    // 077 S3b.6b+ — at the sort's parameter, as written and as repaired: `Colour`'s three.
    let pair = |counted: &str| {
        format!("  sort Pair[T]\n    rule dom(?w: Wrap[T = T]) :- true\n    {counted}\n  end\n")
    };
    let run = "    operation run() -> Int64 effects {Error} = Pair[T = Colour].counted.takeN(5).length()\n";
    for counted in ["rule counted(1) :- dom(?w)", "rule counted(1, ?w: Wrap[T = T]) :- dom(?w)"] {
        assert_eq!(
            crate::common::run_int64(&program(&pair(counted), run), "s35d.Driver.run"),
            Ok(3),
            "{counted}: `Colour`'s three",
        );
    }
}

/// AN EQUATION IS HELD TO WHAT A RULE IS HELD TO (the user, 2026-12-08: an equation rule has no
/// difference from a normal rule, "we have same SortDomain and require in condition"). An
/// untagged law of `Pair` that cites `dom` at the sort's `T` is refused, as `counted` above was
/// until 077 S3b.6b+. An equation takes no `SortDomain` implicitly, as a rule now does: it holds
/// one only by its condition's `require`.
/// Its sides are no columns that carry `T`: an equation reads a type through its condition
/// (WI-582). So the refusal names the two repairs an equation can write, and each loads:
/// `require SortDomainFill[T = A]` under a parameter the law introduces, and the goal at a closed
/// type.
///
/// THE REPAIRS ARE NOT RUN, because nothing that reads such a law gets past its guard, for
/// reasons older than S3.4 (MEASURED 2026-12-08, the same on a build of 2026-12-02). A proof from
/// Γ does not prove `dom(w)` of a parameter `w`, so the law proves no precondition `eq(size(w),
/// 0)`. And the prover leaves out a law whose premise is a rule's predicate (zz7ph's
/// `a_law_whose_premise_is_a_rules_predicate_is_left_out_whole`, which takes the closed type).
/// The design doc's Left has both.
///
/// FAILS with the rule refusal backed out: the law loads. FAILS with the equation's wording
/// backed out: the refusal names a column of `size`.
#[test]
fn an_equation_is_refused_as_a_rule_is_and_names_an_equations_repairs() {
    let pair = |law: &str| {
        format!(
            "  sort Pair[T]\n    rule dom(?w: Wrap[T = T]) :- true\n    \
             operation size(w: Wrap[T = T]) -> Int64 = 0\n    {law}\n  end\n"
        )
    };
    refused_once(
        &program(&pair("rule size(?w) = 0 :- dom(?w)"), ""),
        &[
            "`size` cites `s35d.Pair.dom` at its sort's parameter `T`. An equation holds a \
             `SortDomainFill` only by its condition, and this one requires none at `T`",
            "`rule size[A](?x: A) = … :- require SortDomainFill[T = A], …`, or cite `dom` at a closed type",
        ],
        "the law",
    );
    for repaired in [
        "rule size[A](?w: Wrap[T = A]) = 0 :- require SortDomainFill[T = A], dom(?w)",
        "rule size(?w) = 0 :- Pair[T = Colour].dom(?w)",
    ] {
        let errs = crate::common::load_errors_of(&program(&pair(repaired), ""));
        assert_eq!(errs, Vec::<String>::new(), "{repaired}: the repair loads");
    }
}

/// STEP 1 — A SCOPE'S GOALS ARE READ IN THE CLAUSE'S TERMS: a goal under `not` or `|` passes what
/// a committed goal at the same type would. Two things were missing on the scope's copy of the
/// clause's typing, each driven here:
///
///   * its late positions: `notMade`'s negand `not(Wrap.dom(made()))` is at `made()`'s
///     `Wrap[T = Colour]`, a call's result, and passes `Colour`'s domain (h6323's negands);
///   * its variables, in the clause's terms: `memU`'s recursion in its second branch is at the
///     clause's own element type, which meeting the goal's columns on the copy renamed, and passes
///     the clause's own read (yfd7f's `memU`).
///
/// Both load and answer, reading nothing off a value. Without either, S3.5d's refusal took the
/// goal for one at a type nothing fixes (the probe's 2.2). FAILS with the late positions backed
/// out (`notMade` refused), and with the renaming backed out (`memU` refused). Asked as queries:
/// an operation's citation of a negand over a construction meets a gap older than S3.5d, S2's
/// walk refusing it ("given a variable of its body that nothing types"; the design doc's Left).
#[test]
fn a_scopes_goal_passes_what_a_committed_goal_would() {
    let src = program(
        "  operation made() -> Wrap[T = Colour] = wrap(red)\n  \
         rule notMade(1) :- not(Wrap.dom(made()))\n  \
         rule memU(?x, ?l) :- (?l <=> cons(head: ?x, tail: ?)) | \
         (?l <=> cons(head: ?, tail: ?t), memU(?x, ?t))\n  \
         rule twoIn(?x) :- memU(?x, [red, green])\n",
        "",
    );
    let mut kb = crate::common::load_kb_with(&src);
    let rows = (crate::common::shown_rows(&mut kb, "s35d.notMade"), crate::common::shown_rows(&mut kb, "s35d.twoIn"));
    let definite = |r: &[&str]| r.iter().map(|s| (s.to_string(), true)).collect::<Vec<_>>();
    assert_eq!(
        rows,
        (Vec::new(), definite(&["red", "green"])),
        "`wrap(red)` is in `Wrap`'s domain at `Colour`; `red` and `green` through the recursion",
    );
}

/// A WRITTEN REQUIREMENT OF ANOTHER SPEC DOES NOT ANSWER A PARAMETER'S SLOT. `cite[A](b: Ranked[T
/// = A])` reads `b`'s own `O` slot, a `WeakOrd[T = A]`, when it cites `Ranked.order`; writing
/// `requires Marker[T = A]` beside it leaves that slot to `b`: `cite(mk())` answers `-4`, the
/// value's `Ascending`. The frame's screen asked whether an entry covers the slot's goal by its
/// bindings alone, and two specs both have a `T`: `Marker[T = A]` covered `WeakOrd[T = A]`, the
/// frame held no slot of `b`'s, and the citation was refused, "a requirement the caller writes
/// answers it". FAILS with the screen's spec test backed out, by that refusal. A requirement OF
/// THE SLOT'S SPEC still answers it (0rrqp's
/// `a_collision_with_the_callers_requirement_or_a_second_slot_is_refused`). FAILS under 077
/// S3b.6b++'s [O] too (`wi_v69ps_s3b6pp_provider_chains_test`; measured 2026-12-15), where a
/// parameter a named requirement introduces is asked for its `SortDomain`: `cite` is refused,
/// holding no `SortDomain` at `b.O`.
#[test]
fn a_requirement_of_another_spec_leaves_a_parameters_slot_to_it() {
    let src = r#"
namespace s35dslot
  import anthill.prelude.{Int64, Error, EmptyStream, WeakOrd}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Marker
    sort T = ?
  end
  sort Ascending
    provides WeakOrd[T = Int64]
    operation compare(a: Int64, b: Int64) -> Int64 = Int64.sub(a, b)
  end
  sort Ranked
    sort T = ?
    requires O: WeakOrd[T]
    entity ranked(a: T, b: T)
    rule order(?p: Self, ?c: Int64) :- ?p <=> ranked(a: ?x, b: ?y), WeakOrd.compare(?x, ?y, ?c)
  end
  sort Out
    import s35dslot.Ranked.{ranked}
    operation mk() -> Ranked[T = Int64, O = Ascending] = ranked(a: 1, b: 5)
    operation cite[A](b: Ranked[T = A]) -> Int64 effects {Error, Error[EmptyStream]}
      requires Marker[T = A], SortDomain[T = A] = Ranked.order(b).head.c
    operation cited() -> Int64 effects {Error, Error[EmptyStream]} = cite(mk())
  end
end

namespace anthill.prelude.Int64
  import s35dslot.Marker
  provides Marker[T = Int64]
end
"#;
    assert_eq!(crate::common::run_int64(src, "s35dslot.Out.cited"), Ok(-4), "`b`'s own `Ascending`");
}
