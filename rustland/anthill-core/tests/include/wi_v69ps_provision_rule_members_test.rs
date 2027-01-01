//! WI-20261127-V69PS S2a–S2b (proposal 077 §1–§2) — A PROVISION'S `where` BLOCK HOLDS RULES, and a
//! `SortDomain` block's `fill` is its carrier's domain. A provision is an anonymous sort, and a rule
//! written in its block is a rule of that sort: the converter names each rule of the block, and
//! every application of such a name in the block's rules, `name#Spec` (`fill#SortDomain`) — a name
//! no program can spell, so no name outside the block reaches a block's rule and no clause of the
//! block lands outside it (077 §2, decided 2026-12-03) — and marks the rule with its provision
//! (`Rule.provision`). The loader loads the rules of a `SortDomain` block on its own carrier
//! (`Loader::admit_block_rule`), and `derive_sort_domains` takes its `fill` as the carrier's
//! written domain, as it takes a written `domain`, with the conditions its provision writes
//! (`load::sort_domain_block_conditions`); a goal `SortDomainFill[T = P].fill(x)` at a condition is
//! read through the dictionary the block's `fill` is handed, as a derived clause reads it
//! (`typing::lower_block_condition_goals`). Every other block is refused by name, its rules
//! loading nothing.
//!
//! BACK-OUT, measured at each site (2026-12-03, a switch at each): `derive_sort_domains` not reading
//! the block — [`a_sortdomain_blocks_fill_is_its_carriers_domain`] fails (the column answers the
//! derivation's three values) and so does [`a_block_this_stage_does_not_load_is_refused`] (its
//! domain-twice case loads); the converter not naming the block's rules its own — all three rows
//! fail (the carrier's `fill` answers the block's values); the loader's refusals off —
//! [`a_block_this_stage_does_not_load_is_refused`] fails; for the conditional slice, at
//! [`a_conditional_blocks_fill_reads_its_conditions`]. Measured on S2a: the grammar's
//! `_provides_member` back to operations only — the parity case
//! `testdata/parser-parity/wi777/accept/provision_rule_members.anthill`, which holds both parsers
//! to the form, parses with 5 error nodes, 0 restored.

use anthill_core::intern::SymbolTable;
use anthill_core::kb::term::Term;
use anthill_core::parse::{
    self,
    ir::{Item, RuleHead, SortWithBody},
};

fn find_sort<'a>(items: &'a [Item], syms: &SymbolTable, name: &str) -> Option<&'a SortWithBody> {
    for item in items {
        match item {
            Item::SortWithBody(s) => {
                if s.name.segments.last().is_some_and(|sym| syms.local_name(*sym) == name) {
                    return Some(s);
                }
                if let Some(f) = find_sort(&s.items, syms, name) {
                    return Some(f);
                }
            }
            Item::Namespace(ns) => {
                if let Some(f) = find_sort(&ns.items, syms, name) {
                    return Some(f);
                }
            }
            _ => {}
        }
    }
    None
}

const COLOUR: &str = "namespace v69ps.s2a
  import anthill.prelude.{Int64}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
    provides SortDomain[T = Colour] OPEN
      rule fill(red) :- true
      rule fill(green) :- true
    CLOSE
  end
end
";

/// The block's two rules are rules marked with their provision, their heads named the block's
/// own (`fill#SortDomain`, a name no program can spell), in both body forms; the carrier gets no
/// rule `fill` from them.
#[test]
fn a_where_blocks_rules_are_the_blocks_own() {
    for (open, close) in [("where", "end"), ("where {", "}")] {
        let src = COLOUR.replace("OPEN", open).replace("CLOSE", close);
        let parsed = parse::parse(&src).unwrap_or_else(|e| panic!("`{open} … {close}` should parse: {e:?}"));
        let sort = find_sort(&parsed.items, &parsed.symbols, "Colour").expect("the sort Colour");
        let mut heads: Vec<(String, bool)> = Vec::new();
        for item in &sort.items {
            let Item::Rule(r) = item else { continue };
            for h in &r.heads {
                if let RuleHead::Term(t) = h {
                    if let Term::Fn { functor, .. } = parsed.terms.get(*t) {
                        heads.push((parsed.symbols.local_name(*functor).to_owned(), r.provision.is_some()));
                    }
                }
            }
        }
        assert_eq!(
            heads,
            [("fill#SortDomain".to_owned(), true), ("fill#SortDomain".to_owned(), true)],
            "`{open} … {close}`"
        );
    }
}

/// The program of the rows below: `Colour`'s domain written in its block as `red` and `green`,
/// and `Nat`'s recursive block.
const DOMAINS: &str = "namespace v69ps.s2b
  import anthill.prelude.{Int64, String, List, Error, EmptyStream}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
    entity blue
    provides SortDomainFill[T = Colour] where
      rule fill(red) :- true
      rule fill(green) :- true
    end
  end
  import v69ps.s2b.Colour.{red, green, blue}
  rule all(?x: Colour) :- true
  sort Nat
    entity z
    entity s(p: Nat)
    provides SortDomainFill[T = Nat] where
      rule fill(z) :- true
      rule fill(s(p: ?p)) :- fill(?p)
    end
  end
  import v69ps.s2b.Nat.{z, s}
  rule nats(?n: Nat) :- true
end
";

/// A `SortDomain` BLOCK'S `fill` IS ITS CARRIER'S DOMAIN (077 §1): a column typed `Colour` answers
/// the block's `red` and `green`, not the three values the derivation gives; and a block's rule
/// calls its sibling, `fill(?p)` in `Nat`'s, so the domain answers `z`, `s(z)`, `s(s(z))` in order.
/// FAILS with `derive_sort_domains` not reading the block (the column answers 3).
///
/// The program also wrote a rule of `Colour`'s own named `fill` beside the block, which took none
/// of the block's clauses (077 §2: a head in a block names the block's own rule) and answered
/// `green`. Since kernel-language §8.7 (2026-12-18), a name written both in the sort and in its
/// block is refused at load: `wi_v69ps_s3b_line_rule_members_test`, `both_fill`.
#[test]
fn a_sortdomain_blocks_fill_is_its_carriers_domain() {
    let mut kb = crate::common::load_kb_with(DOMAINS);
    let shown = |kb: &mut anthill_core::kb::KnowledgeBase, qn: &str| -> Vec<String> {
        crate::common::query_unary(kb, qn)
            .iter()
            .map(|(v, definite)| {
                assert!(*definite, "{qn}: definite");
                anthill_core::persistence::print::TermPrinter::new(kb).print_value(v)
            })
            .collect()
    };
    let colours = shown(&mut kb, "v69ps.s2b.all");
    assert_eq!(colours.len(), 2, "the block's two values: {colours:?}");
    assert!(colours.iter().any(|c| c.ends_with("red")) && colours.iter().any(|c| c.ends_with("green")), "{colours:?}");
    let first: Vec<String> = shown_n(&mut kb, "v69ps.s2b.nats", 3);
    assert!(first[0].ends_with("z") && first[1].contains("s(p: ") && first[2].contains("s(p: s(p: "), "{first:?}");
}

/// The first `n` answers of the unary relation `qn`, as printed.
fn shown_n(kb: &mut anthill_core::kb::KnowledgeBase, qn: &str, n: usize) -> Vec<String> {
    use anthill_core::kb::resolve::ResolveConfig;
    use anthill_core::kb::term::{Term, Var};
    let sym = kb.try_resolve_symbol(qn).expect("the relation");
    let r = kb.intern("r");
    let v = kb.fresh_var(r);
    let var = kb.alloc(Term::Var(Var::Global(v)));
    let goal = kb.alloc(Term::Fn {
        functor: sym,
        pos_args: smallvec::SmallVec::from_elem(var, 1),
        named_args: smallvec::SmallVec::new(),
    });
    let config = ResolveConfig {
        max_solutions: n,
        ..ResolveConfig::default()
    };
    kb.resolve(&[goal], &config).expect("the query types")
        .iter()
        .map(|sol| {
            let value = kb.reify_value(&anthill_core::eval::Value::term(var), &sol.subst);
            anthill_core::persistence::print::TermPrinter::new(kb).print_value(&value)
        })
        .collect()
}

/// The program of the conditional rows: `Box`'s block reads its element's domain through its
/// provision's condition; `Pair`'s two conditions are written in the other order than its
/// parameters; `Holder`'s domain is derived, through `Box`'s block; `Opt`'s block is unconditional
/// on a parameterised carrier; `countAt` is handed its dictionary by its caller, built from the
/// provision's row.
const CONDITIONAL: &str = "namespace v69ps.s2b.cond
  import anthill.prelude.{Int64, Error, EmptyStream, List}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
    entity blue
  end
  sort One
    entity one
  end
  sort Box[T]
    entity nobox
    entity box(v: T)
    provides SortDomainFill[T = Box[T = T]] :- SortDomainFill[T = T] where
      rule fill(nobox) :- true
      rule fill(box(v: ?v)) :- SortDomainFill[T = T].fill(?v)
    end
  end
  sort Pair[A, B]
    entity pair(a: A, b: B)
    provides SortDomainFill[T = Pair[A = A, B = B]] :- SortDomainFill[T = B], SortDomainFill[T = A] where
      rule fill(pair(a: ?a, b: ?b)) :- SortDomainFill[T = A].fill(?a), SortDomainFill[T = B].fill(?b)
    end
  end
  sort Holder[A]
    entity h(b: Box[T = A])
  end
  sort Opt[T]
    entity none
    entity some(v: T)
    provides SortDomainFill[T = Opt[T = T]] where
      rule fill(none) :- true
    end
  end
  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
  end
  rule atColour(?b: Box[T = Colour]) :- true
  rule atOne(?b: Box[T = One]) :- true
  rule atBox(?b: Box[T = Box[T = One]]) :- true
  rule pairs(?p: Pair[A = Colour, B = One]) :- true
  rule holders(?h: Holder[A = One]) :- true
  rule opts(?o: Opt[T = Colour]) :- true
  sort Driver
    operation countAt[X]() -> Int64 effects {Error} requires SortDomain[T = X] =
      Wrap[T = X].el.takeN(10).length()
    operation boxOne() -> Int64 effects {Error} = countAt[X = Box[T = One]]()
    operation boxColour() -> Int64 effects {Error} = countAt[X = Box[T = Colour]]()
    operation listAt[X]() -> List[T = (x: X)] effects {Error} requires SortDomain[T = X] =
      Wrap[T = X].el.takeN(10).collect()
    operation pairList() -> List[T = (x: Pair[A = Colour, B = One])] effects {Error} =
      listAt[X = Pair[A = Colour, B = One]]()
  end
end
";

/// A CONDITIONAL `SortDomain` BLOCK'S `fill` READS ITS CONDITIONS (077 S2b): `Box`'s
/// `SortDomainFill[T = T].fill(?v)` fills `?v` from the domain of its element type, so `Box` answers 4
/// / 2 / 3 at `Colour` / `One` / `Box[T = One]` — at a typed column, whose dictionary is built from
/// the domain table at load, and through `countAt`'s requirement, whose dictionary is built from
/// the provision's row at the call. `Pair`'s conditions are read in the order its provision writes
/// them, `B` before `A`: its `a` answers `Colour`'s values and its `b` `One`'s. A derived domain
/// reaches the block through its dictionary (`Holder`'s two values), and an unconditional block
/// on a parameterised carrier answers what it writes (`Opt`'s `none`). FAILS with the block's
/// conditions not recorded (`load::sort_domain_block_conditions`: the load is refused, the goals
/// unread), with the goals not lowered (`typing::lower_block_condition_goals`: the same), with the
/// conditions in the parameters' order (`pairList`: `a` read from `One`'s domain), and
/// with the conditions read from the dictionary's first slot (`sub_offset` 0: no answer moves
/// past `nobox`). Since 077 S3.1, which derives a domain's rows for every sort, it also FAILS with
/// `sort_domain_derive`'s `already` answering nothing (measured): a derived row stands beside the
/// block's conditional one, and the block's goals are refused as unread brackets.
#[test]
fn a_conditional_blocks_fill_reads_its_conditions() {
    let mut kb = crate::common::load_kb_with(CONDITIONAL);
    let shown = |kb: &mut anthill_core::kb::KnowledgeBase, r: &str| -> Vec<String> {
        let qn = format!("v69ps.s2b.cond.{r}");
        crate::common::query_unary(kb, &qn)
            .iter()
            .map(|(v, definite)| {
                assert!(*definite, "{qn}: definite");
                anthill_core::persistence::print::TermPrinter::new(kb).print_value(v)
            })
            .collect()
    };
    assert_eq!(shown(&mut kb, "atColour"), ["nobox", "box(v: red)", "box(v: green)", "box(v: blue)"]);
    assert_eq!(shown(&mut kb, "atOne"), ["nobox", "box(v: one)"]);
    assert_eq!(shown(&mut kb, "atBox"), ["nobox", "box(v: nobox)", "box(v: box(v: one))"]);
    assert_eq!(
        shown(&mut kb, "pairs"),
        ["pair(a: red, b: one)", "pair(a: green, b: one)", "pair(a: blue, b: one)"]
    );
    assert_eq!(shown(&mut kb, "holders"), ["h(b: nobox)", "h(b: box(v: one))"]);
    assert_eq!(shown(&mut kb, "opts"), ["none"]);
    let mut interp = crate::common::interp_for(CONDITIONAL);
    for (entry, want) in [("boxOne", 2), ("boxColour", 4)] {
        let got = interp
            .call(&format!("v69ps.s2b.cond.Driver.{entry}"), &anthill_core::eval::HostValue::all(&[]))
            .map(|h| h.value);
        assert!(
            matches!(got, Ok(anthill_core::eval::Value::Int(n)) if n == want),
            "{entry}: {want} values through the caller's dictionary, got {got:?}"
        );
    }
    let pairs = interp
        .call("v69ps.s2b.cond.Driver.pairList", &anthill_core::eval::HostValue::all(&[]))
        .map(|h| h.value)
        .unwrap_or_else(|e| panic!("pairList: {e:?}"));
    assert_eq!(
        crate::common::show_value(interp.kb(), &pairs),
        "[(x: pair(a: red, b: one)), (x: pair(a: green, b: one)), (x: pair(a: blue, b: one))]",
        "`Pair`'s values through the caller's dictionary, each field from its own condition"
    );
}

/// A BLOCK THIS STAGE DOES NOT LOAD IS REFUSED BY NAME, its rules loading nothing: a `SortDomain`
/// block on another sort than its carrier (077 open question 5), one with no `fill`; a sort writing its
/// domain twice, in two blocks (077 §5.1); a block rule with a label
/// or a head the block does not rename, whose name would reach outside the block (077 §2). Before
/// the review, the label and the nullary `flag` loaded, reachable from outside, and the two
/// blocks' clauses joined. A conditional block is refused where a condition is not `SortDomain` at
/// one of the carrier's parameters — a concrete type, another spec — or where the carrier
/// provides `SortDomain` in another clause too, conditional or not (the typer then lays the
/// dictionary out as alternatives, with no condition slot); and a goal at a parameter the
/// provision takes no condition at is refused as unread, as a spec's rule goal is outside a block.
/// S2c's: a block of another spec that leaves a member of its spec unwritten, or a second block
/// of one spec at a provider (its clauses would join the first's); a member goal no requirement
/// of the clause covers (it loaded and answered nothing before S2c), or two do. (A third, `fill`
/// under a `Fillable` requirement, whose dictionary a `fill` relation read one slot off, went with
/// `Fillable`, removed 2026-12-19: `wi_v69ps_s3b_no_fillable_test`.) Measured with
/// each check off (2026-12-03): the uncovered goal loads with `typing::refuse_uncovered_member_goals`
/// off; the second block with `Loader::admit_block_rule`'s one-block check off; the two
/// requirements and the `Fillable` one are refused no longer as such with the member weave off
/// (`collect_covered_member_goals`); the review's three load clean with their checks off — the
/// parameterless spec's block (`load::file_block_members`), the equation's right side (the
/// guards' pass), and its guard (`typing::refuse_uncovered_member_goals` reading an equation).
/// Since 077 S3.1: the `Pair` block FAILS with `sort_domain_derive`'s `already` answering nothing
/// (measured, two refusals: a derived row stands beside the block's, and each goal is refused as
/// unread). A witness's block FAILS with the witness refusal off (`typing::
/// sort_domain_off_its_carrier` answering `None`: a clean load). Since 2026-12-19 a rule a block's
/// spec does not declare is refused (`L2`, `rest`, `down`): they FAIL under [HR] of
/// `wi_v69ps_s3b_line_rule_members_test` (`L2` says the block writes no rule `pick`), and `rest`
/// under its [RS] as well, a second error for the bracket its refused rules write (MEASURED).
#[test]
fn a_block_this_stage_does_not_load_is_refused() {
    let program = |body: &str| format!(
        "namespace v69ps.s2b.refused\n  import anthill.prelude.{{Int64, String}}\n  import anthill.reflect.{{SortDomain, SortDomainFill}}\n  sort Named\n    sort T = ?\n    operation name(x: T) -> String\n  end\n  sort Pick\n    sort T = ?\n    rule pick(?x)\n  end\n{body}end\n"
    );
    for (body, said) in [
        // S2c: a block of another spec implements every rule member its spec declares, once at a
        // provider; a member goal is read through a requirement the clause states, one, and
        // `fill` through a `SortDomain` one.
        // A rule its spec does not declare is refused first (user, 2026-12-19, "Refuse them
        // now"). A block that writes `Pick`'s other rules and not `pick` is
        // `wi_v69ps_s3b_line_rule_members_test`'s `block_no_rule`.
        (
            "  sort L2\n    entity c\n    provides Pick[T = L2] where\n      rule helper(?x) :- true\n    end\n  end\n",
            "`Pick` declares no rule `helper`",
        ),
        (
            "  sort L3\n    entity c\n    provides Pick[T = L3] where\n      rule pick(c) :- true\n    end\n    provides Pick[T = L3] where\n      rule pick(c) :- true\n    end\n  end\n",
            "has a `Pick` block already",
        ),
        ("  rule bad(?x) :- Pick.pick(?x)\n", "no requirement of the clause covers this goal"),
        (
            "  rule two[A, B](?x: A, ?y: B) :- Pick[T = A], Pick[T = B], Pick.pick(?x)\n",
            "covered by distinct carrier requirements",
        ),
        // S2c's conditional slice: a goal at a parameter the provision takes no condition at is
        // read by no one; a provider that provides the spec in another clause too has no slot
        // for the block to read.
        (
            "  sort Box[T]\n    entity box(v: T)\n    provides Pick[T = Box[T = T]] where\n      rule pick(box(v: ?v)) :- Pick[T = T].pick(?v)\n    end\n  end\n",
            "through a condition of the provision",
        ),
        (
            "  sort Box[T]\n    entity box(v: T)\n    provides Pick[T = Box[T = T]] :- Pick[T = T] where\n      rule pick(box(v: ?v)) :- Pick[T = T].pick(?v)\n    end\n    provides Pick[T = Box[T = T]]\n  end\n",
            "provides `Pick` in another clause too",
        ),
        // Found building S2c's second slice: a helper of a conditional block that calls a member
        // relation calls it with no dictionary. Refused for that until 2026-12-19; since, every
        // rule a block's spec does not declare is (user, "Refuse them now").
        (
            "  sort L[T]\n    entity lnil\n    entity lcons(h: T, t: L[T = T])\n    provides SortDomainFill[T = L[T = T]] :- SortDomainFill[T = T] where\n      rule fill(lnil) :- true\n      rule fill(lcons(h: ?h, t: ?t)) :- SortDomainFill[T = T].fill(?h), rest(?t)\n      rule rest(?t) :- fill(?t)\n    end\n  end\n",
            "`SortDomainFill` declares no rule `rest`",
        ),
        (
            "  sort Tr[T]\n    entity leaf(v: T)\n    entity node(l: Tr[T = T])\n    provides Pick[T = Tr[T = T]] :- Pick[T = T] where\n      rule pick(leaf(v: ?v)) :- Pick[T = T].pick(?v)\n      rule pick(node(l: ?l)) :- down(?l)\n      rule down(?l) :- pick(?l)\n    end\n  end\n",
            "`Pick` declares no rule `down`",
        ),
        // Found by the review of S2c's first slice: a block of a spec with no type parameter wrote
        // rules no requirement could read; a member goal in a directional equation's right side
        // was woven into a dispatch nothing runs, and in its guard loaded, never handed a
        // dictionary.
        (
            "  sort NoParam\n    rule nop(?x)\n  end\n  sort Q\n    entity q\n    provides NoParam where\n      rule nop(q) :- true\n    end\n  end\n",
            "`NoParam` has no type parameter",
        ),
        (
            "  operation pickOne[A](x: A) -> A\n  rule pickOne[A](?x: A) <=> Pick.pick(?x) :- Pick[T = A] @[simp]\n",
            "an equation's side is a term nothing runs as one",
        ),
        (
            "  operation pickOne[A](x: A) -> A\n  rule pickOne[A](?x: A) <=> ?x :- Pick[T = A], Pick.pick(?x) @[simp]\n",
            "an equation's guard is run by the rewriter, which hands it none",
        ),
        (
            // Refused at the provision's row since 077 S3.1, once; the block says nothing.
            "  sort Colour\n    entity red\n  end\n  sort W\n    entity w\n    provides SortDomainFill[T = Colour] where\n      rule fill(?x) :- true\n    end\n  end\n",
            "is written only on its carrier",
        ),
        (
            "  sort Colour\n    entity red\n    provides SortDomain[T = Colour] where\n      rule helper(?x) :- true\n    end\n  end\n",
            "writes no rule `check`",
        ),
        // Found by the review: a block rule's name must be the block's alone — no label, no head
        // the block does not rename — and a carrier has one block.
        (
            "  sort Colour\n    entity red\n    provides SortDomainFill[T = Colour] where\n      rule lbl: fill(red) :- true\n    end\n  end\n",
            "takes no label",
        ),
        (
            "  sort Colour\n    entity red\n    provides SortDomainFill[T = Colour] where\n      rule fill(?x) :- ?x <=> red(), flag\n      rule flag :- true\n    end\n  end\n",
            "with an application as each head",
        ),
        (
            "  sort Colour\n    entity red\n    entity green\n    provides SortDomainFill[T = Colour] where\n      rule fill(red) :- true\n    end\n    provides SortDomainFill[T = Colour] where\n      rule fill(green) :- true\n    end\n  end\n",
            "has a `SortDomainFill` block already",
        ),
        // S2b's conditional slice: a condition is `SortDomainFill` or `SortDomain` at one of the carrier's parameters,
        // the provision is the carrier's one of its spec, and a goal reads a condition.
        (
            "  sort One\n    entity one\n  end\n  sort Box[T]\n    entity nobox\n    entity box(v: T)\n    provides SortDomainFill[T = Box[T = T]] :- SortDomainFill[T = One] where\n      rule fill(nobox) :- true\n    end\n  end\n",
            "its condition `SortDomainFill[T = One]` is not `SortDomainFill` or `SortDomain` at one of `Box`'s parameters",
        ),
        (
            "  sort Box[T]\n    entity nobox\n    entity box(v: T)\n    provides SortDomainFill[T = Box[T = T]] :- Named[T = T] where\n      rule fill(nobox) :- true\n    end\n  end\n",
            "is not `SortDomainFill` or `SortDomain` at one of `Box`'s parameters",
        ),
        (
            "  sort Box[T]\n    entity nobox\n    entity box(v: T)\n    provides SortDomainFill[T = Box[T = T]] :- SortDomainFill[T = T] where\n      rule fill(nobox) :- true\n    end\n    provides SortDomain[T = Box[T = T]]\n  end\n",
            "a `provides SortDomain` line with no rule `check`",
        ),
        (
            "  sort Box[T]\n    entity nobox\n    entity box(v: T)\n    provides SortDomainFill[T = Box[T = T]] where\n      rule fill(nobox) :- true\n    end\n    provides SortDomain[T = Box[T = T]] :- SortDomain[T = T]\n  end\n",
            "a `provides SortDomain` line with no rule `check`",
        ),
        (
            "  sort Box[T]\n    entity nobox\n    entity box(v: T)\n    provides SortDomainFill[T = Box[T = T]] :- SortDomainFill[T = T] where\n      rule fill(nobox) :- true\n    end\n    provides SortDomain[T = Box[T = T]] :- SortDomain[T = T]\n  end\n",
            "a `provides SortDomain` line with no rule `check`",
        ),
        // A refused block loads nothing: its member goal is not refused again, as unread.
        (
            "  sort One\n    entity one\n  end\n  sort Box[T]\n    entity nobox\n    entity box(v: T)\n    provides SortDomainFill[T = Box[T = T]] :- SortDomainFill[T = One] where\n      rule fill(nobox) :- true\n      rule fill(box(v: ?v)) :- SortDomainFill[T = T].fill(?v)\n    end\n  end\n",
            "is not `SortDomainFill` or `SortDomain` at one of `Box`'s parameters",
        ),
        // Found while building the conditional slice: a `fill` of two arguments, or none, loaded
        // and answered nothing.
        (
            "  sort Colour\n    entity red\n    provides SortDomainFill[T = Colour] where\n      rule fill(red, ?y) :- true\n    end\n  end\n",
            "takes one argument",
        ),
        (
            "  sort Colour\n    entity red\n    provides SortDomainFill[T = Colour] where\n      rule fill() :- true\n    end\n  end\n",
            "takes one argument",
        ),
        (
            "  sort Pair[A, B]\n    entity pair(a: A, b: B)\n    provides SortDomainFill[T = Pair[A = A, B = B]] where\n      rule fill(pair(a: ?a, b: ?b)) :- SortDomainFill[T = A].fill(?a), SortDomainFill[T = B].fill(?b)\n    end\n    provides SortDomain[T = Pair[A = A, B = B]] :- SortDomain[T = A] where\n      rule check(pair(a: ?a, b: ?b), ?rest, ?rest) :- SortDomain[T = A].check(?a, [], ?), SortDomain[T = B].check(?b, [], ?)\n    end\n  end\n",
            "through a condition of the provision",
        ),
    ] {
        let src = program(body);
        // The converter refuses a label and a head the block does not rename, as the parse.
        let errs = match anthill_core::parse::parse(&src) {
            Ok(_) => crate::common::load_errors_of(&src),
            Err(_) => crate::common::parse_errs(&src),
        };
        crate::common::assert_refused_naming(&errs, &[said], body);
        // Once: no refusal is joined by another for the same fault.
        assert_eq!(errs.len(), 1, "{body}: one refusal, got {errs:#?}");
    }
}


/// The program of S2c's rows: a spec `Pick` with one rule member, provided by `Colour` and
/// `Letter` with blocks; a guarded relation over each member, `picks` over `Pick.pick` and
/// `fillAt` over `SortDomain`'s `fill`; operations that cite them at a type, handing the
/// dictionary a requirement at it is built from.
const MEMBERS: &str = "namespace v69ps.s2c
  import anthill.prelude.{Int64, Error, EmptyStream, List}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Pick
    sort T = ?
    rule pick(?x)
  end
  sort Colour
    entity red
    entity green
    entity blue
    provides Pick[T = Colour] where
      rule pick(red) :- true
      rule pick(?x) :- ?x <=> blue()
    end
  end
  sort Letter
    entity a
    entity b
    provides Pick[T = Letter] where
      rule pick(b) :- true
    end
  end
  rule picks[A](?x: A) :- Pick[T = A], Pick.pick(?x)
  rule fillAt[A](?x: A) :- SortDomainFill[T = A], SortDomainFill.fill(?x)
  sort Driver
    operation listPicks[X]() -> List[T = (x: X)] effects {Error} requires Pick[T = X], anthill.reflect.SortDomain[T = X] =
      picks[A = X]().takeN(10).collect()
    operation listFill[X]() -> List[T = (x: X)] effects {Error} requires SortDomain[T = X] =
      fillAt[A = X]().takeN(10).collect()
    operation colourPicks() -> List[T = (x: Colour)] effects {Error} = listPicks[X = Colour]()
    operation letterPicks() -> List[T = (x: Letter)] effects {Error} = listPicks[X = Letter]()
    operation colours() -> List[T = (x: Colour)] effects {Error} = listFill[X = Colour]()
  end
end
";

/// A SPEC'S RULE MEMBER IS READ THROUGH ITS REQUIREMENT'S DICTIONARY (077 S2c): under `Pick[T =
/// A]`, `Pick.pick(?x)` runs the relation the provider the dictionary names writes in its block —
/// `Colour`'s two clauses, `red` and `blue`, at `Colour`; `Letter`'s `b` at `Letter` — and under
/// `SortDomain[T = A]`, `SortDomainFill.fill(?x)` runs the provider's domain, `Colour`'s three values.
/// Before S2c both relations loaded and answered nothing (`Pick.pick` has no clause). FAILS with
/// the goals not woven (`typing::collect_covered_member_goals`: the load is refused, each goal
/// uncovered) and with the blocks' members not filed (`load::file_block_members`: `apply_member`
/// finds no relation, and the picks answer nothing).
#[test]
fn a_rule_member_is_read_through_its_requirements_dictionary() {
    let mut interp = crate::common::interp_for(MEMBERS);
    for (entry, want) in [
        ("colourPicks", "[(x: red), (x: blue)]"),
        ("letterPicks", "[(x: b)]"),
        ("colours", "[(x: red), (x: green), (x: blue)]"),
    ] {
        let got = interp
            .call(&format!("v69ps.s2c.Driver.{entry}"), &anthill_core::eval::HostValue::all(&[]))
            .map(|h| h.value)
            .unwrap_or_else(|e| panic!("{entry}: {e:?}"));
        assert_eq!(crate::common::show_value(interp.kb(), &got), want, "{entry}");
    }
}


/// The program of S2c's conditional rows: `Pick` blocks on parameterised carriers, each reading
/// its condition — `Box` its element's `Pick`, `Bag` its element's `SortDomain`, `Pair` two
/// `Pick` conditions written `B` before `A`.
const COND_MEMBERS: &str = "namespace v69ps.s2c2
  import anthill.prelude.{Int64, Error, EmptyStream, List}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Pick
    sort T = ?
    rule pick(?x)
  end
  sort Colour
    entity red
    entity green
    entity blue
    provides Pick[T = Colour] where
      rule pick(red) :- true
      rule pick(?x) :- ?x <=> blue()
    end
  end
  sort Letter
    entity a
    entity b
    provides Pick[T = Letter] where
      rule pick(b) :- true
    end
  end
  sort Box[T]
    entity nobox
    entity box(v: T)
    provides Pick[T = Box[T = T]] :- Pick[T = T] where
      rule pick(nobox) :- true
      rule pick(box(v: ?v)) :- Pick[T = T].pick(?v)
    end
  end
  sort Bag[T]
    entity bag(v: T)
    provides Pick[T = Bag[T = T]] :- SortDomain[T = T] where
      rule pick(bag(v: ?v)) :- SortDomainFill[T = T].fill(?v)
    end
  end
  sort Pair[A, B]
    entity pair(a: A, b: B)
    provides Pick[T = Pair[A = A, B = B]] :- Pick[T = B], Pick[T = A] where
      rule pick(pair(a: ?a, b: ?b)) :- Pick[T = A].pick(?a), Pick[T = B].pick(?b)
    end
  end
  rule picks[A](?x: A) :- Pick[T = A], Pick.pick(?x)
  sort Driver
    operation listPicks[X]() -> List[T = (x: X)] effects {Error} requires Pick[T = X], anthill.reflect.SortDomain[T = X] =
      picks[A = X]().takeN(10).collect()
    operation boxes() -> List[T = (x: Box[T = Colour])] effects {Error} = listPicks[X = Box[T = Colour]]()
    operation bags() -> List[T = (x: Bag[T = Colour])] effects {Error} = listPicks[X = Bag[T = Colour]]()
    operation pairs() -> List[T = (x: Pair[A = Colour, B = Letter])] effects {Error} =
      listPicks[X = Pair[A = Colour, B = Letter]]()
  end
end
";

/// A CONDITIONAL BLOCK OF ANY SPEC READS ITS CONDITIONS (077 S2c): `Box`'s `Pick[T = T].pick(?v)`
/// is read through slot `k` of the block's own dictionary — the `Pick` dictionary of its element,
/// which the requirement machinery laid out there — so `Box[T = Colour]` picks `nobox` and
/// `Colour`'s `red` and `blue`; `Bag`'s `SortDomainFill[T = T].fill(?v)` fills from its element's
/// domain, `Colour`'s three values; `Pair`'s conditions are read in the order its provision
/// writes them, `a` from `Colour`'s picks and `b` from `Letter`'s. FAILS with the pass reading
/// `SortDomain` blocks alone (`typing::lower_block_condition_goals`: the goals are refused as
/// unread), with `apply_member` not reading a slot (`lower_apply_member`: no dictionary there),
/// and with the conditions read in reverse (`pairs`: `a` from `Letter`'s).
#[test]
fn a_conditional_block_of_any_spec_reads_its_conditions() {
    let mut interp = crate::common::interp_for(COND_MEMBERS);
    for (entry, want) in [
        ("boxes", "[(x: nobox), (x: box(v: red)), (x: box(v: blue))]"),
        ("bags", "[(x: bag(v: red)), (x: bag(v: green)), (x: bag(v: blue))]"),
        ("pairs", "[(x: pair(a: red, b: b)), (x: pair(a: blue, b: b))]"),
    ] {
        let got = interp
            .call(&format!("v69ps.s2c2.Driver.{entry}"), &anthill_core::eval::HostValue::all(&[]))
            .map(|h| h.value)
            .unwrap_or_else(|e| panic!("{entry}: {e:?}"));
        assert_eq!(crate::common::show_value(interp.kb(), &got), want, "{entry}");
    }
}

/// The program of the recursion rows: a list whose `SortDomain` block recurses on its tail, a tree
/// whose `Pick` block recurses on its children, and a `Pick` block whose condition goal stands
/// under a disjunction.
const RECURSIVE: &str = "namespace v69ps.rec
  import anthill.prelude.{Int64, Error, EmptyStream, List}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Pick
    sort T = ?
    rule pick(?x)
  end
  sort Colour
    entity red
    entity green
    provides Pick[T = Colour] where
      rule pick(red) :- true
    end
  end
  sort L[T]
    entity lnil
    entity lcons(h: T, t: L[T = T])
    provides SortDomainFill[T = L[T = T]] :- SortDomainFill[T = T] where
      rule fill(lnil) :- true
      rule fill(lcons(h: ?h, t: ?t)) :- SortDomainFill[T = T].fill(?h), fill(?t)
    end
  end
  sort Tr[T]
    entity leaf(v: T)
    entity node(l: Tr[T = T], r: Tr[T = T])
    provides Pick[T = Tr[T = T]] :- Pick[T = T] where
      rule pick(leaf(v: ?v)) :- Pick[T = T].pick(?v)
      rule pick(node(l: ?l, r: ?r)) :- pick(?l), pick(?r)
    end
  end
  sort Or[T]
    entity or(v: T)
    provides Pick[T = Or[T = T]] :- Pick[T = T] where
      rule pick(or(v: ?v)) :- (Pick[T = T].pick(?v) | ?v <=> green())
    end
  end
  rule lists(?x: L[T = Colour]) :- true
  rule picks[A](?x: A) :- Pick[T = A], Pick.pick(?x)
  sort Driver
    operation listPicks[X]() -> List[T = (x: X)] effects {Error} requires Pick[T = X], anthill.reflect.SortDomain[T = X] =
      picks[A = X]().takeN(3).collect()
    operation trees() -> List[T = (x: Tr[T = Colour])] effects {Error} = listPicks[X = Tr[T = Colour]]()
    operation ors() -> List[T = (x: Or[T = Colour])] effects {Error} = listPicks[X = Or[T = Colour]]()
  end
end
";

/// A CONDITIONAL BLOCK'S OWN RECURSION READS THE DICTIONARY IT WAS HANDED (077 S2c): `fill(?t)` in
/// `L`'s block and `pick(?l)` in `Tr`'s are its own member at its own type, read through the
/// clause's dictionary as a derived clause recurses — so the list's tail is filled from `Colour`'s
/// domain at every depth, and the tree's leaves from `Colour`'s picks. A condition goal under a
/// disjunction is read there too (`Or`: `red`, and `green` from the other branch). FOUND building
/// S2c's second slice, in S2b's committed code: the recursive call carried no dictionary, so its
/// read built one from the value's type, its element unknown — the list answered `lcons(h: red,
/// t: lcons(h: ?_, t: lnil))` and the tree raised. FAILS with the own-member calls not lowered
/// (`typing::block_members`' `Lowered::Own`): the same two answers. The disjunction FAILS with
/// the lowering at the top level only (the goal under it is refused as unread). Since 077 S3.1 it
/// also FAILS with `sort_domain_derive`'s `already` answering nothing (measured: the load is
/// refused, the block's goals unread).
///
/// Since 077 S4 step 6 the list's `fill`, which the program writes, gives its lists IN THE ORDER
/// OF SIZE, as a `fill` that the compiler makes does (question 10 of `docs/design/077-s4-plan.md`;
/// `wi_v69ps_s4_step6_every_fill_alike_test`): both lists of one colour before a list of two.
/// Until then the head of a list never left `red`: `lnil`, `lcons(red, lnil)`, `lcons(red,
/// lcons(red, lnil))`. The trees are built through `Pick`, which is no `SortDomain`, and keep the
/// order of their rules. The list FAILS under that step's [F], with those three answers first.
#[test]
fn a_conditional_blocks_recursion_reads_its_own_dictionary() {
    let mut kb = crate::common::load_kb_with(RECURSIVE);
    assert_eq!(
        shown_n(&mut kb, "v69ps.rec.lists", 4),
        [
            "lnil",
            "lcons(h: red, t: lnil)",
            "lcons(h: green, t: lnil)",
            "lcons(h: red, t: lcons(h: red, t: lnil))",
        ]
    );
    let mut interp = crate::common::interp_for(RECURSIVE);
    for (entry, want) in [
        (
            "trees",
            "[(x: leaf(v: red)), (x: node(l: leaf(v: red), r: leaf(v: red))), (x: node(l: leaf(v: red), r: node(l: leaf(v: red), r: leaf(v: red))))]",
        ),
        ("ors", "[(x: or(v: red)), (x: or(v: green))]"),
    ] {
        let got = interp
            .call(&format!("v69ps.rec.Driver.{entry}"), &anthill_core::eval::HostValue::all(&[]))
            .map(|h| h.value)
            .unwrap_or_else(|e| panic!("{entry}: {e:?}"));
        assert_eq!(crate::common::show_value(interp.kb(), &got), want, "{entry}");
    }
}
