//! 077 S3b (WI-20261127-V69PS), kernel-language §8.7 — A `provides` LINE TAKES THE SORT'S OWN
//! RULES, as it takes the sort's own operations (user, 2026-12-18: "It should be the same.";
//! the spec text: "Apply as shown"):
//!
//! ```text
//! sort Colour
//!   entity red
//!   rule pick(red) :- true
//!   provides Pick[T = Colour]      -- `Pick.pick` at `Colour` is `Colour.pick`
//! end
//! ```
//!
//! A rule written inside a `where` block belongs to the block only. A name written both in the
//! sort and in its block is refused at load. A member neither writes is the derived one where
//! there is one (a sort's domain), and is refused at load where there is none. So:
//!
//!  * a block holds its spec's members only: a helper rule written in it is refused at load, as a
//!    helper operation is, and is written in the sort's body (proposal 066 §5 question 2; user,
//!    2026-12-19, "Refuse them now");
//!  * a member a block does not write is the sort's own rule of its name, as an operation the
//!    block does not write is the sort's own;
//!  * a `provides SortDomain` line takes the sort's own `fill` as its domain, and its own `check`
//!    beside it; with no own `fill`, the domain is derived, as before;
//!  * the sort's own rule is an ordinary rule of the sort: a dispatch to it hands it no
//!    dictionary of the spec, and its goals read what they read when it is called by name. What
//!    it is handed is the domain its typed column reads at the sort's parameter, from the
//!    provision's `SortDomain` condition (since 2026-12-19, `wi_v69ps_s3b_member_domain_test`);
//!  * a rule that takes another number of arguments than the spec declares is refused, in the
//!    sort and in a block alike (MEASURED: a block's `pick(red, red)` for `rule pick(?x)` loaded,
//!    and the dispatch answered nothing);
//!  * a forwarding (`Mid provides Pick[T = T]`) owes nothing: its values are its providers'.
//!
//! Not built, and refused loudly: a domain whose `fill` and `check` are written in two places (a
//! block's `fill` beside the sort's own `check`), and a sort's own `check` on a `SortDomain` line
//! with no own `fill`.
//!
//! The programs are those of `docs/measurements/077-s3b/rule-member/`, whose `before.txt` and
//! `after.txt` hold what the build before the step and the build after it answer.
//!
//! WHICH TESTS FAIL WHEN THE CHANGE IS BACKED OUT — MEASURED with temporary switches, one at a
//! time, each named at the test it fails:
//!  * [L] `load::file_line_members` files nothing and refuses nothing;
//!  * [D] `load::derive_sort_domains` reads no `provides SortDomain` line
//!    (`provides_sort_domain_on_a_line` answers false);
//!  * [B] neither `Loader::admit_block_rule` (a `SortDomain` block) nor `load::file_block_members`
//!    (another spec's) refuses a member written in the sort and in its block;
//!  * [HR] neither `Loader::block_refusal` (a `SortDomain` block) nor `load::file_block_members`
//!    (another spec's) refuses a rule the block's spec does not declare;
//!  * [RS] the sweeps of unread brackets and `require` goals read a refused block's rules
//!    (`Loader::in_a_refused_block` answers false);
//!  * [A] `load::member_arity_misfit` answers `None`;
//!  * [O] `load::file_block_members` does not take the sort's own rule for a member the block
//!    does not write;
//!  * [M] `load::derive_sort_domains` does not refuse a block's `fill` beside the sort's `check`;
//!  * [F] `load::file_line_members` holds a forwarding (`typing::written_provision_forwards`
//!    answers false).
//!
//! Two rows went with `Fillable` (removed 2026-12-19, `wi_v69ps_s3b_no_fillable_test`): a line
//! of `Fillable` beside the sort's own `fill` (`fillable_line`, failing under [L]) and a
//! `Fillable` block (`fillable_block`, failing under [P], `load::file_block_members` reading it
//! as any other spec's block). Their refusals were removed with them.
//!
//! PASSING EITHER WAY, BY DESIGN: how a dispatch treats the sort's own rule
//! (`crate::kb::WrittenIn::Sort`). `lower_apply_member` and `fill_goal` hand it no dictionary of
//! the spec (`lower_apply_member` hands a typed column's domain read the provision's condition,
//! since 2026-12-19: `wi_v69ps_s3b_member_domain_test` holds that, and no program here has one),
//! the waiting clause in front of its `check` hands its cases nothing, the weave of a conditional
//! block's reads skips it, and a copy of its `fill` in a derived `check` is not read as a block's
//! clause. Each was backed out alone, and all seven tests passed: a dictionary handed to a rule
//! reaches only its reads of the spec it answers, and a sort's own rule that reads its spec at
//! its own parameter is refused at load (`rule-cond`, `rule-cond2`, `rule-cond3` and `sd-cond` in
//! the measurements), so it has none. They say what the spec says: a `provides` line's conditions
//! reach no body.

use anthill_core::eval::HostValue;

use crate::common::{interp_for, load_errors_of, load_kb_with, query_unary, show_value};

/// The definite answers of the unary relation `qn`, as printed.
fn answers(src: &str, qn: &str) -> Vec<String> {
    let mut kb = load_kb_with(src);
    query_unary(&mut kb, qn)
        .into_iter()
        .filter(|(_, definite)| *definite)
        .map(|(v, _)| show_value(&kb, &v))
        .collect()
}

/// What the operation `qn`, which takes no argument, returns, as printed.
fn run(src: &str, qn: &str) -> String {
    let mut interp = interp_for(src);
    let v = interp
        .call(qn, &HostValue::all(&[]))
        .map(|h| h.value)
        .unwrap_or_else(|e| panic!("`{qn}` must run: {e:?}"));
    show_value(interp.kb(), &v)
}

/// `Colour` writes `pick` in its body and provides `Pick` on a line; `Letter` writes it in a
/// block. `picks[A]` reads `Pick.pick` through a requirement's dictionary, as a generic caller does.
const LINE: &str = "namespace s3b.line.own
  import anthill.prelude.{Int64, Error, List}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Pick
    sort T = ?
    rule pick(?x)
  end
  sort Colour
    entity red
    entity green
    entity blue
    rule pick(red) :- true
    rule pick(?x) :- ?x <=> blue()
    provides Pick[T = Colour]
  end
  sort Letter
    entity a
    entity b
    provides Pick[T = Letter] where
      rule pick(b) :- true
    end
  end
  rule picks[A](?x: A) :- Pick[T = A], Pick.pick(?x)
  rule q(?x) :- Pick[Colour].pick(?x)
  sort Driver
    operation listPicks[X]() -> List[T = (x: X)] effects {Error} requires Pick[T = X], SortDomain[T = X] =
      picks[A = X]().takeN(10).collect()
    operation colourPicks() -> List[T = (x: Colour)] effects {Error} = listPicks[X = Colour]()
    operation letterPicks() -> List[T = (x: Letter)] effects {Error} = listPicks[X = Letter]()
  end
end
";

/// A LINE TAKES THE SORT'S OWN RULE: `Pick.pick` at `Colour` is `Colour.pick`, through the
/// bracket (`q`) and through a requirement's dictionary (`colourPicks`). FAILS under [L]: the
/// program loads, `q` answers nothing and `colourPicks` fails at run time ("`Colour` implements
/// no rule `pick` of `Pick`"), as before the step. The block (`letterPicks`) and the rule called
/// by name are the controls: they pass either way, by design.
#[test]
fn a_line_takes_the_sorts_own_rule() {
    assert_eq!(answers(LINE, "s3b.line.own.q"), ["red", "blue"]);
    assert_eq!(run(LINE, "s3b.line.own.Driver.colourPicks"), "[(x: red), (x: blue)]");
    assert_eq!(run(LINE, "s3b.line.own.Driver.letterPicks"), "[(x: b)]");
    assert_eq!(answers(LINE, "s3b.line.own.Colour.pick"), ["red", "blue"]);
}

/// A block writes `spare`; the sort writes `pick`.
const BLOCK_OWN: &str = "namespace s3b.line.blockown
  import anthill.prelude.{Int64, Error}
  sort Pick2
    sort T = ?
    rule pick(?x)
    rule spare(?x)
  end
  sort Colour
    entity red
    entity green
    rule pick(green) :- true
    provides Pick2[T = Colour] where
      rule spare(red) :- true
    end
  end
  rule q(?x) :- Pick2[Colour].pick(?x)
  rule s(?x) :- Pick2[Colour].spare(?x)
end
";

/// A block writes an operation alone; the sort writes the spec's rule.
const OP_BLOCK: &str = "namespace s3b.line.opblock
  import anthill.prelude.{Int64, Error}
  sort Pick
    sort T = ?
    operation size(x: T) -> Int64
    rule pick(?x)
  end
  sort Colour
    entity red
    entity green
    rule pick(red) :- true
    provides Pick[T = Colour] where
      operation size(x: Colour) -> Int64 = 1
    end
  end
  rule q(?x) :- Pick[Colour].pick(?x)
  sort Driver
    operation sizeOf[X](x: X) -> Int64 requires Pick[T = X] = Pick.size(x)
    operation colourSize() -> Int64 = sizeOf[X = Colour](Colour.red())
  end
end
";

/// A MEMBER A BLOCK DOES NOT WRITE IS THE SORT'S OWN RULE, as an operation the block does not
/// write is the sort's own: `pick` is `Colour`'s `green`, `spare` the block's `red`; and beside a
/// block of operations alone, `pick` is `Colour`'s `red` while `size` is the block's. FAILS under
/// [O] for `BLOCK_OWN` (refused: "the block writes no rule `pick`"), as before the step; and
/// under [L] for `OP_BLOCK` (it loads, and `q` answers nothing: a run-time "implements no rule
/// `pick`", as before the step). The block's own members (`s`, `colourSize`) are controls.
#[test]
fn a_member_a_block_does_not_write_is_the_sorts_own() {
    assert_eq!(answers(BLOCK_OWN, "s3b.line.blockown.q"), ["green"]);
    assert_eq!(answers(BLOCK_OWN, "s3b.line.blockown.s"), ["red"]);
    assert_eq!(answers(OP_BLOCK, "s3b.line.opblock.q"), ["red"]);
    assert_eq!(run(OP_BLOCK, "s3b.line.opblock.Driver.colourSize"), "1");
}

/// `W`, which has no constructors, provides `Pick` at `Colour` on a line and writes `pick`.
const WITNESS: &str = "namespace s3b.line.witness
  import anthill.prelude.{Int64, Error}
  sort Pick
    sort T = ?
    rule pick(?x)
  end
  sort Colour
    entity red
    entity green
  end
  sort W
    rule pick(Colour.green) :- true
    provides Pick[T = Colour]
  end
  rule q(?x) :- Pick[Colour].pick(?x)
end
";

/// `Box[T]` provides `Pick` at `Box[T]` on a line, under a condition; its own `pick` reads none.
const COND_LINE: &str = "namespace s3b.line.cond
  import anthill.prelude.{Int64, Error}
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
  sort Box[T]
    entity box(v: T)
    rule pick(?x) :- ?x <=> box(v: Letter.a())
    provides Pick[T = Box[T = T]] :- Pick[T = T]
  end
  rule q(?x) :- Pick[Box[Letter]].pick(?x)
  rule direct(?x: Box[Letter]) :- Box.pick(?x)
end
";

/// A WITNESS's LINE AND A CONDITIONAL LINE TAKE THE SORT'S OWN RULE too: `W`'s `green`, and
/// `Box`'s `box(v: a)`, through the dispatch as by name. FAILS under [L] (both load, and `q`
/// answers nothing), as before the step. `direct` is the control.
#[test]
fn a_witness_line_and_a_conditional_line_take_the_sorts_own_rule() {
    assert_eq!(answers(WITNESS, "s3b.line.witness.q"), ["green"]);
    assert_eq!(answers(COND_LINE, "s3b.line.cond.q"), ["box(v: a)"]);
    assert_eq!(answers(COND_LINE, "s3b.line.cond.direct"), ["box(v: a)"]);
}

/// `Colour`'s own `pick` reads `Pick` at `Letter`.
const OWN_READS: &str = "namespace s3b.line.ownreads
  import anthill.prelude.{Int64, Error}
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
  sort Colour
    entity red
    entity green
    rule pick(red) :- true
    rule pick(?x) :- Pick[Letter].pick(?y), ?x <=> green()
    provides Pick[T = Colour]
  end
  rule q(?x) :- Pick[Colour].pick(?x)
  rule direct(?x) :- Colour.pick(?x)
end
";

/// THE SORT'S OWN RULE IS CALLED AS BY NAME: its read of `Pick` at `Letter` is its own, and it
/// answers `red` and `green` through the dispatch as it does called by name. FAILS under [L]
/// (`q` answers nothing). `direct` is the control.
#[test]
fn the_sorts_own_rule_is_called_as_by_name() {
    assert_eq!(answers(OWN_READS, "s3b.line.ownreads.q"), ["red", "green"]);
    assert_eq!(answers(OWN_READS, "s3b.line.ownreads.direct"), ["red", "green"]);
}

/// `Hue` writes `fill` and `check` in its body and provides `SortDomainFill` and `SortDomain` on two lines; its own
/// `check` holds `hr` alone. `Shade` writes `fill` alone, so its `check` is derived from that
/// `fill`. `Tone` writes `fill` and provides nothing: its `fill` is an ordinary rule.
const SD: &str = "namespace s3b.line.sd
  import anthill.prelude.{Int64, Error, List}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Letter
    entity a
    entity b
  end
  sort Hue
    entity hr
    entity hg
    entity hb
    rule fill(hr) :- true
    rule fill(?x) :- SortDomainFill[Letter].fill(?y), ?y <=> Letter.b(), ?x <=> hg()
    rule check(hr, ?rest, ?rest) :- true
    provides SortDomainFill[T = Hue]
    provides SortDomain[T = Hue]
  end
  sort Shade
    entity sr
    entity sg
    rule fill(sr) :- true
    provides SortDomainFill[T = Shade]
  end
  sort Tone
    entity tr
    entity tg
    rule fill(tr) :- true
  end
  rule fillAt[A](?x: A) :- SortDomainFill[T = A], SortDomainFill.fill(?x)
  rule q(?x) :- SortDomainFill[Hue].fill(?x)
  rule col(?x: Hue) :- true
  rule checkedR(?x) :- ?x <=> Hue.hr(), SortDomain[Hue].check(?x, [], ?)
  rule checkedG(?x) :- ?x <=> Hue.hg(), SortDomain[Hue].check(?x, [], ?)
  rule shades(?x) :- SortDomainFill[Shade].fill(?x)
  rule shadeR(?x) :- ?x <=> Shade.sr(), SortDomain[Shade].check(?x, [], ?)
  rule shadeG(?x) :- ?x <=> Shade.sg(), SortDomain[Shade].check(?x, [], ?)
  rule tones(?x) :- SortDomainFill[Tone].fill(?x)
  sort Driver
    operation listFill[X]() -> List[T = (x: X)] effects {Error} requires SortDomain[T = X] =
      fillAt[A = X]().takeN(10).collect()
    operation hues() -> List[T = (x: Hue)] effects {Error} = listFill[X = Hue]()
  end
end
";

/// A `provides SortDomainFill` LINE TAKES THE SORT'S OWN `fill` AS ITS DOMAIN, and a `provides
/// SortDomain` line its own `check`:
/// `Hue`'s domain is `hr` and `hg` — through the bracket, a typed column and a requirement's
/// dictionary — and its `check` holds `hr` and not `hg`, which its `fill` lists; `Shade`'s
/// `check`, derived from its own `fill`, holds `sr` and not `sg`. FAILS under [D]: `Hue`'s and
/// `Shade`'s domains are derived from their constructors (`hr`, `hg`, `hb`; `sr`, `sg`), as
/// before the step. `Tone`, with no line, is the control: its domain is derived either way.
#[test]
fn a_sortdomain_line_takes_the_sorts_own_fill_and_check() {
    assert_eq!(answers(SD, "s3b.line.sd.q"), ["hr", "hg"]);
    assert_eq!(answers(SD, "s3b.line.sd.col"), ["hr", "hg"]);
    assert_eq!(run(SD, "s3b.line.sd.Driver.hues"), "[(x: hr), (x: hg)]");
    assert_eq!(answers(SD, "s3b.line.sd.checkedR"), ["hr"]);
    assert_eq!(answers(SD, "s3b.line.sd.checkedG"), Vec::<String>::new());
    assert_eq!(answers(SD, "s3b.line.sd.shades"), ["sr"]);
    assert_eq!(answers(SD, "s3b.line.sd.shadeR"), ["sr"]);
    assert_eq!(answers(SD, "s3b.line.sd.shadeG"), Vec::<String>::new());
    assert_eq!(answers(SD, "s3b.line.sd.tones"), ["tr", "tg"]);
}

/// `Mid` provides `Pick` at its own parameter, on a line, and writes no `pick`.
const FORWARD: &str = "namespace s3b.line.fwd
  import anthill.prelude.{Int64, Error}
  sort Pick
    sort T = ?
    rule pick(?x)
  end
  sort Mid
    sort T = ?
    provides Pick[T = T]
  end
  sort Colour
    entity red
    entity green
    provides Mid[T = Colour] where
      rule pick(red) :- true
    end
  end
  rule q(?x) :- Mid[Colour].pick(?x)
end
";

/// A FORWARDING OWES NOTHING: `Mid`'s line leaves `pick` to `Mid`'s providers, and `Colour`'s
/// answers. FAILS under [F]: the program is refused, "`Mid` provides `Pick` and writes no rule
/// `pick`".
#[test]
fn a_forwarding_line_owes_no_rule() {
    assert_eq!(answers(FORWARD, "s3b.line.fwd.q"), ["red"]);
}

/// The head of each refused program: a `Pick` spec and a `Colour` with two constructors.
fn program(ns: &str, colour_body: &str) -> String {
    format!(
        "namespace s3b.line.{ns}
  import anthill.prelude.{{Int64, Error}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}
  sort Pick
    sort T = ?
    operation size(x: T) -> Int64
    rule pick(?x)
    rule spare(?x)
  end
  sort Colour
    entity red
    entity green
{colour_body}  end
end
"
    )
}

/// EACH PROGRAM IS REFUSED AT LOAD, with one error that says why. Under a back-out these load,
/// or say another thing: [L] `no_own_rule`, `operations_alone`, `arity` and `block_and_line`
/// (`block_and_line` loaded before the step, and the block's `pick` answered); [B] `both` and
/// `both_fill`; [A] `arity` and `block_arity`; [M] `mixed` and `check_arity`; [D]
/// `own_check_alone`. Before the step each loaded, and a dispatch to its
/// member answered nothing, or the block's rule, or a domain that left the written rule out.
/// `block_no_rule` is refused either way, by design: it was before the step, with a sentence that
/// did not name the sort.
#[test]
fn a_member_neither_writes_or_writes_twice_is_refused() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "no_own_rule",
            "    rule spare(red) :- true\n    operation size(x: Colour) -> Int64 = 1\n    provides Pick[T = Colour]\n",
            "`s3b.line.no_own_rule.Colour` provides `Pick` and writes no rule `pick`",
        ),
        (
            "operations_alone",
            "    rule spare(red) :- true\n    provides Pick[T = Colour] where\n      operation size(x: Colour) -> Int64 = 1\n    end\n",
            "the block writes no rule `pick`, nor does `s3b.line.operations_alone.Colour`",
        ),
        (
            "block_no_rule",
            "    provides Pick[T = Colour] where\n      rule spare(red) :- true\n      operation size(x: Colour) -> Int64 = 1\n    end\n",
            "the block writes no rule `pick`, nor does `s3b.line.block_no_rule.Colour`",
        ),
        (
            "both",
            "    rule pick(red) :- true\n    rule spare(red) :- true\n    provides Pick[T = Colour] where\n      rule pick(green) :- true\n      operation size(x: Colour) -> Int64 = 1\n    end\n",
            "`pick` is written both in `s3b.line.both.Colour` and in this block",
        ),
        (
            "arity",
            "    rule pick(red, red) :- true\n    rule spare(red) :- true\n    operation size(x: Colour) -> Int64 = 1\n    provides Pick[T = Colour]\n",
            "`s3b.line.arity.Colour`'s rule `pick` takes 2 argument(s), and `Pick` declares `pick` with 1",
        ),
        (
            "block_arity",
            "    provides Pick[T = Colour] where\n      rule pick(red, red) :- true\n      rule spare(red) :- true\n      operation size(x: Colour) -> Int64 = 1\n    end\n",
            "its rule `pick` takes 2 argument(s), and `Pick` declares `pick` with 1",
        ),
        (
            "both_fill",
            "    rule fill(red) :- true\n    provides SortDomainFill[T = Colour] where\n      rule fill(green) :- true\n    end\n",
            "`fill` is written both in `s3b.line.both_fill.Colour` and in this block",
        ),
        (
            "mixed",
            "    rule check(red, ?rest, ?rest) :- true\n    provides SortDomainFill[T = Colour] where\n      rule fill(red) :- true\n    end\n",
            "`s3b.line.mixed.Colour`'s `SortDomainFill` block writes `fill`, and `s3b.line.mixed.Colour` writes its own `check`",
        ),
        (
            "own_check_alone",
            "    rule check(red, ?rest, ?rest) :- true\n    provides SortDomain[T = Colour]\n",
            "`s3b.line.own_check_alone.Colour` writes its own `check`",
        ),
        (
            "block_and_line",
            "    provides Pick[T = Colour] where\n      rule pick(red) :- true\n      rule spare(red) :- true\n      operation size(x: Colour) -> Int64 = 1\n    end\n    provides Pick[T = Colour]\n",
            "`s3b.line.block_and_line.Colour` provides `Pick` in another clause too, which has a `where` block",
        ),
        (
            "check_arity",
            "    rule check(?a, ?b) :- true\n    provides SortDomainFill[T = Colour] where\n      rule fill(red) :- true\n    end\n",
            "writes a rule `check` that takes 2 argument(s): `check` is `SortDomain`'s member",
        ),
    ];
    let wrong: Vec<String> = cases
        .iter()
        .filter_map(|(ns, body, says)| {
            let errors = load_errors_of(&program(ns, body));
            (errors.len() != 1 || !errors[0].contains(says))
                .then(|| format!("{ns}: one error saying {says:?}, got {errors:#?}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// `Pick` declares `pick` only. `Colour`'s block writes `pick`, which calls `near`, a HELPER: no
/// member of `Pick`. `in_sort` writes `near(green)` in `Colour`'s body, `in_block` writes
/// `near(red)` in the block.
fn helper_program(in_sort: bool, in_block: bool) -> String {
    let sort_near = if in_sort { "    rule near(green) :- true\n" } else { "" };
    let block_near = if in_block { "      rule near(red) :- true\n" } else { "" };
    format!(
        "namespace s3b.line.helper
  sort Pick
    sort T = ?
    rule pick(?x)
  end
  sort Colour
    entity red
    entity green
{sort_near}    provides Pick[Colour] where
{block_near}      rule pick(?x) :- near(?x)
    end
  end
  rule q(?x) :- Pick[Colour].pick(?x)
end
"
    )
}

/// A HELPER RULE IS WRITTEN OUTSIDE THE BLOCK (proposal 066 §5 question 2, for a rule as for an
/// operation; user, 2026-12-19, "Refuse them now"): one written in the block is refused at load,
/// one error, and so is one beside a rule of the sort of its name — for being a helper, not for the
/// name written twice, since the spec's members are asked first (`load::file_block_members`).
/// FAILS under [HR]: both load, and `q` answers the block's `red`; beside the sort's `near`, the
/// name then has two meanings, the block's `red` and `Colour.near`'s `green` (MEASURED). The
/// control, the helper written in `Colour`'s body alone: `q` answers its `green` through the
/// block's `pick`, by design either way. A `SortDomain` block's helper is refused where the block
/// is admitted (`wi_v69ps_s3b_check_member_test`).
#[test]
fn a_helper_rule_is_written_outside_the_block() {
    for (in_sort, in_block) in [(false, true), (true, true)] {
        let errors = load_errors_of(&helper_program(in_sort, in_block));
        assert!(
            errors.len() == 1
                && errors[0].contains(
                    "`Pick` declares no rule `near`. A provision's block holds that spec's own members"
                ),
            "near in the sort: {in_sort}; one error naming `near`, got {errors:#?}"
        );
    }
    assert_eq!(answers(&helper_program(true, false), "s3b.line.helper.q"), ["green"]);
}

/// A generic rule to call with a bracket, and `Colour`, whose body ends with `block`.
fn refused_block_program(block: &str) -> String {
    format!(
        "namespace s3b.line.refused
  import anthill.reflect.{{SortDomain, SortDomainFill}}
  rule anyOf[A](?x: A) :- true
  sort Colour
    entity red
    entity green
{block}  end
end
"
    )
}

/// A BLOCK REFUSED WHERE IT IS ADMITTED SAYS ONE THING: its rules load nothing, and what they write
/// is not reported again as unread — a call's bracket, a receiver's bracket, a `require` goal
/// (`Loader::in_a_refused_block`). The first three blocks are refused for a helper, the last for
/// being a second block of one spec, a refusal older than the helper's that had the same fault.
/// FAILS under [RS]: each gives a second error, "call-site type arguments `anyOf[…](…)` are not
/// supported here", "a companion receiver's type bracket is not read here", "`require` at … states
/// a requirement of a rule, and is read only as a goal of a rule's body", and the first again.
/// FAILS under [HR] as well: the `call` and `receiver` blocks load clean, and the `require` one is
/// refused for its `require` alone (MEASURED).
#[test]
fn a_refused_blocks_rules_are_not_reported_again() {
    let helper = "`SortDomainFill` declares no rule `step`";
    let cases: &[(&str, &str, &str)] = &[
        (
            "call",
            "    provides SortDomainFill[T = Colour] where\n      rule fill(?x) :- step(?x)\n      rule step(?x) :- anyOf[A = Colour](?x)\n    end\n",
            helper,
        ),
        (
            "receiver",
            "    provides SortDomainFill[T = Colour] where\n      rule fill(?x) :- step(?x)\n      rule step(?x) :- SortDomainFill[T = Colour].fill(?x)\n    end\n",
            helper,
        ),
        (
            "require",
            "    provides SortDomainFill[T = Colour] where\n      rule fill(?x) :- step(?x)\n      rule step(?x) :- require SortDomain[T = Colour], anyOf(?x)\n    end\n",
            helper,
        ),
        (
            "second",
            "    provides SortDomainFill[T = Colour] where\n      rule fill(red) :- true\n    end\n    provides SortDomainFill[T = Colour] where\n      rule fill(?x) :- anyOf[A = Colour](?x)\n    end\n",
            "has a `SortDomainFill` block already",
        ),
    ];
    let wrong: Vec<String> = cases
        .iter()
        .filter_map(|(what, block, says)| {
            let errors = load_errors_of(&refused_block_program(block));
            (errors.len() != 1 || !errors[0].contains(says))
                .then(|| format!("{what}: one error saying {says:?}, got {errors:#?}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
