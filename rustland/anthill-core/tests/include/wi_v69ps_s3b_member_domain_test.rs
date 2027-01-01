//! 077 S3b (WI-20261127-V69PS), kernel-language §8.7 — A RULE MEMBER'S DOMAIN, THROUGH THE SPEC
//! (user, 2026-12-19: "A written condition", and "Refuse at load"):
//!
//! ```text
//! sort Box[T]
//!   entity nobox
//!   entity box(v: T)
//!   rule pick(?x: Box[T]) :- true
//!   provides Pick[T = Box[T = T]] :- SortDomain[T = T]
//! end
//! ```
//!
//! A call through the spec — `Pick[Box[Letter]].pick(?x)`, or a goal at a requirement of `Pick` —
//! hands the member the provider's dictionary and nothing else. The column `?x: Box[T]` reads the
//! domain of `Box`'s `T`, which a call by name fills from its bracket. Through the spec it is read
//! from the provision's condition `SortDomain[T = T]`. Before, the call left it open, and every
//! answer came back conditional: "the type `Box[T = ?_]` of a typed column is open … no citation
//! passed it". The same for the domain a goal of the member needs at the sort's parameter, which
//! the rule takes with no line written (kernel-language §5.3): `rule pick(?x) :- Wrap[T =
//! T].el(?y), …`, or a goal `SortDomain[T = T]`. A goal that needs it at a type built of the
//! parameter whose domain the rule takes whole (a written `SortDomain[T = Option[T = T]]`) reads a
//! condition written at that type. A sort-level `requires SortDomain[T = T]`, which conditions
//! every provision, is read as such a condition. Refused at load, at the member's head:
//!
//!  * a column or a goal that needs the `SortDomain` at a type over the provider's parameters,
//!    where the provision states no `SortDomain` condition at that type;
//!  * a column whose type has a type variable of the rule's own: written (`rule pick[U](?x: Box[T
//!    = U])`), or worked out from the body (`rule pick(?x) :- ?x <=> nobox` is `Box[T = ?]`). A call
//!    through the spec fixes the provider's parameters and no other type.
//!
//! The programs are those of `docs/measurements/077-s3b/open-column-type/`, whose `before.txt` and
//! `after.txt` hold what the build before the step and the build after it answer.
//!
//! WHICH TESTS FAIL WHEN THE CHANGE IS BACKED OUT — MEASURED 2026-12-19 with temporary switches,
//! one at a time, over the 173 tests of `wi_v69ps` (each fails only the tests named at it):
//!  * [C] `KnowledgeBase::lower_apply_member` hands a `MemberRead::Condition` read nothing;
//!  * [V] `typing::route_member_reads` refuses no column with a type variable of the rule's own;
//!  * [N] `typing::route_member_reads` refuses no column at a parameter the provision states no
//!    `SortDomain` condition at;
//!  * [S] `typing::block_members::lowered_goal` matches no bracket at a frame slot;
//!  * [G] `typing::route_member_reads` reads no implicit read of a goal's type
//!    (`domain_type_read_type`): handed nothing, and refused nowhere, as before;
//!  * [R] `typing::block_members::sort_domain_conditions` reads no sort-level `requires`.

use crate::common::{load_errors_of, load_kb_with, query_unary, show_value};

/// Every answer of the unary relation `qn`, as printed, each with whether it is definite.
fn answers(src: &str, qn: &str) -> Vec<(String, bool)> {
    let mut kb = load_kb_with(src);
    query_unary(&mut kb, qn)
        .into_iter()
        .map(|(v, definite)| (show_value(&kb, &v), definite))
        .collect()
}

/// `answers`, each of which must be definite.
fn definite(src: &str, qn: &str) -> Vec<String> {
    let all = answers(src, qn);
    assert!(
        all.iter().all(|(_, definite)| *definite),
        "`{qn}`: every answer must be definite, got {all:?}"
    );
    all.into_iter().map(|(v, _)| v).collect()
}

/// `Box`'s own `pick`, taken by a `provides` line, and `Crate`'s, written in a block. Each column
/// is typed at the provider's parameter, and each provision states `SortDomain` there.
const WRITTEN: &str = "namespace s3b.member.domain
  import anthill.prelude.{Bool}
  import anthill.reflect.{SortDomain}
  sort Pick
    sort T = ?
    rule pick(?x: T)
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
    rule pick(?x: Box[T]) :- true
    provides Pick[T = Box[T = T]] :- SortDomain[T = T]
  end
  sort Crate[T]
    entity empty
    entity crate(v: T)
    provides Pick[T = Crate[T = T]] :- SortDomain[T = T] where
      rule pick(?x: Crate[T]) :- true
    end
  end
  rule letterBoxes(?x: Box[Letter]) :- Pick[Box[Letter]].pick(?x)
  rule boolBoxes(?x: Box[Bool]) :- Pick[Box[Bool]].pick(?x)
  rule letterCrates(?x: Crate[Letter]) :- Pick[Crate[Letter]].pick(?x)
  rule picks[A](?x: A) :- Pick[T = A], Pick.pick(?x)
  rule viaRequirement(?x: Box[Letter]) :- picks[A = Box[Letter]](?x)
  rule byName(?x: Box[Letter]) :- Box[T = Letter].pick(?x)
end
";

/// `Bag`'s block writes its `pick` at `Bag`'s parameter, and also reads its `Pick` condition by
/// a bracket goal.
const BAG: &str = "namespace s3b.member.bag
  import anthill.reflect.{SortDomain}
  sort Pick
    sort T = ?
    rule pick(?x: T)
  end
  sort Letter
    entity a
    entity b
    provides Pick[T = Letter] where
      rule pick(b) :- true
    end
  end
  sort Bag[T]
    entity bag(v: T)
    provides Pick[T = Bag[T = T]] :- Pick[T = T], SortDomain[T = T] where
      rule pick(?x: Bag[T]) :- Pick[T].pick(?y), ?x <=> bag(v: ?y)
    end
  end
  rule letterBags(?x: Bag[Letter]) :- Pick[Bag[Letter]].pick(?x)
end
";

/// `Bin`'s `pick` writes no type: its goal `Wrap[T = T].el(?y)` needs `T`'s domain, which the
/// rule writes, `SortDomain[T = T]`. `Jar`'s writes a goal `SortDomain[T = Option[T = T]]`, whose
/// domain it takes whole, and its provision states a condition at that type beside `T`'s.
const GOAL: &str = "namespace s3b.member.goal
  import anthill.prelude.{Option}
  import anthill.reflect.{SortDomain}
  sort Pick
    sort T = ?
    rule pick(?x: T)
  end
  sort Letter
    entity a
    entity b
    provides Pick[T = Letter] where
      rule pick(b) :- true
    end
  end
  sort Wrap[T]
    rule el(?x: T) :- true
  end
  sort Bin[T]
    entity bin(v: T)
    rule pick(?x: Bin[T]) :- SortDomain[T = T], Wrap[T = T].el(?y), ?x <=> bin(v: ?y)
    provides Pick[T = Bin[T = T]] :- SortDomain[T = T]
  end
  sort Jar[T]
    entity nojar
    rule pick(?x: Jar[T]) :- SortDomain[T = Option[T = T]], ?x <=> nojar
    provides Pick[T = Jar[T = T]] :- SortDomain[T = T], SortDomain[T = Option[T = T]]
  end
  rule letterBins(?x: Bin[Letter]) :- Pick[Bin[Letter]].pick(?x)
  rule letterJars(?x: Jar[Letter]) :- Pick[Jar[Letter]].pick(?x)
  rule binsByName(?x: Bin[Letter]) :- Bin[T = Letter].pick(?x)
end
";

/// THE SORT'S OWN RULE, THROUGH THE SPEC: its column `?x: Box[T]` generates every `Box` of the
/// type the call fixes, from the domain the provision's condition holds — `Letter`'s at
/// `Box[Letter]`, `Bool`'s at `Box[Bool]`, and through a requirement's dictionary (`picks`).
/// FAILS under [C]: the one answer is conditional, and unbound (`?_`): the column fills from no
/// domain. The call by name (`byName`) is the control: its bracket fills the column, and it passes
/// either way.
#[test]
fn the_sorts_own_rule_reads_the_conditions_domain() {
    let letters = ["nobox", "box(v: a)", "box(v: b)"];
    assert_eq!(definite(WRITTEN, "s3b.member.domain.letterBoxes"), letters);
    assert_eq!(
        definite(WRITTEN, "s3b.member.domain.boolBoxes"),
        ["nobox", "box(v: true)", "box(v: false)"]
    );
    assert_eq!(definite(WRITTEN, "s3b.member.domain.viaRequirement"), letters);
    assert_eq!(definite(WRITTEN, "s3b.member.domain.byName"), letters);
}

/// A BLOCK'S RULE, THROUGH THE SPEC: the same, written in the provision's block (`Crate`); and a
/// block's rule that also reads its `Pick` condition by a bracket goal (`Bag`). FAILS under [C]
/// (`Crate`'s one answer is conditional and unbound) and under [S] (`Bag`'s goal `Pick[T].pick(?y)`
/// is not read through its condition, and the program is refused: "a sort's type bracket on
/// `…Pick.pick` in a rule body is not read").
#[test]
fn a_blocks_rule_reads_the_conditions_domain() {
    assert_eq!(
        definite(WRITTEN, "s3b.member.domain.letterCrates"),
        ["empty", "crate(v: a)", "crate(v: b)"]
    );
    assert_eq!(definite(BAG, "s3b.member.bag.letterBags"), ["bag(v: b)"]);
}

/// `Tin` and `Can` state `SortDomain` in their sort-level `requires`, which conditions every
/// provision (kernel-language §8.7): `Tin`'s own `pick` on a line, `Can`'s in a block.
const SORT_LEVEL: &str = "namespace s3b.member.sortlevel
  import anthill.reflect.{SortDomain}
  sort Pick
    sort T = ?
    rule pick(?x: T)
  end
  sort Letter
    entity a
    entity b
    provides Pick[T = Letter] where
      rule pick(b) :- true
    end
  end
  sort Tin[T]
    requires SortDomain[T = T]
    entity notin
    entity tin(v: T)
    rule pick(?x: Tin[T]) :- true
    provides Pick[T = Tin[T = T]]
  end
  sort Can[T]
    requires SortDomain[T = T]
    entity nocan
    entity can(v: T)
    provides Pick[T = Can[T = T]] where
      rule pick(?x: Can[T]) :- true
    end
  end
  rule letterTins(?x: Tin[Letter]) :- Pick[Tin[Letter]].pick(?x)
  rule letterCans(?x: Can[Letter]) :- Pick[Can[Letter]].pick(?x)
end
";

/// A SORT-LEVEL `requires SortDomain[T = T]` IS READ AS A CONDITION: the provider's dictionary
/// holds it after the spec's own chain, and the column reads it there, on a line and in a block.
/// FAILS under [R]: the program is refused, asking for the condition on the provision; and under
/// [C]: the one answer is conditional and unbound.
#[test]
fn a_sort_level_requirement_is_read_as_the_condition() {
    assert_eq!(
        definite(SORT_LEVEL, "s3b.member.sortlevel.letterTins"),
        ["notin", "tin(v: a)", "tin(v: b)"]
    );
    assert_eq!(
        definite(SORT_LEVEL, "s3b.member.sortlevel.letterCans"),
        ["nocan", "can(v: a)", "can(v: b)"]
    );
}

/// A GOAL'S DOMAIN, THROUGH THE SPEC: `Bin`'s goal `Wrap[T = T].el(?y)` generates `Letter`'s
/// values at `Bin[Letter]`, from the condition at `T`; `Jar`'s goal `SortDomain[T = Option[T =
/// T]]` holds, from the condition at `Option[T = T]`. Every answer definite. FAILS under [G] and
/// under [C]: `letterBins`' one answer is conditional, and unbound, `bin(v: ?_)` (the test stops
/// there). The call by name (`binsByName`) is the control: its bracket fills the read, and it
/// passes either way.
#[test]
fn a_goals_domain_is_read_from_the_condition() {
    assert_eq!(definite(GOAL, "s3b.member.goal.letterBins"), ["bin(v: a)", "bin(v: b)"]);
    assert_eq!(definite(GOAL, "s3b.member.goal.letterJars"), ["nojar"]);
    assert_eq!(definite(GOAL, "s3b.member.goal.binsByName"), ["bin(v: a)", "bin(v: b)"]);
}

/// The refused programs: `Pick`, `Letter`, `Wrap`, and `Box`, whose body ends with `body`.
fn refused_program(body: &str) -> String {
    format!(
        "namespace s3b.member.refused
  import anthill.prelude.{{Option}}
  import anthill.reflect.{{SortDomain}}
  sort Pick
    sort T = ?
    rule pick(?x: T)
  end
  sort Letter
    entity a
    entity b
    provides Pick[T = Letter] where
      rule pick(b) :- true
    end
  end
  sort Wrap[T]
    rule el(?x: T) :- true
  end
  sort Box[T]
    entity nobox
    entity box(v: T)
{body}  end
  rule q(?x: Box[Letter]) :- Pick[Box[Letter]].pick(?x)
end
"
    )
}

/// NO CONDITION: a column at `Box`'s parameter, on a provision that states no `SortDomain` there
/// — on a line and in a block. Refused at load, naming the line to write. FAILS under [N]: the
/// first program loads (the test stops there). The control is the same program with the
/// condition, which loads and answers (`the_sorts_own_rule_reads_the_conditions_domain`).
#[test]
fn a_column_at_a_parameter_needs_the_condition() {
    for body in [
        "    rule pick(?x: Box[T]) :- ?x <=> nobox\n    provides Pick[T = Box[T = T]]\n",
        "    provides Pick[T = Box[T = T]] where\n      rule pick(?x: Box[T]) :- ?x <=> nobox\n    end\n",
    ] {
        let errors = load_errors_of(&refused_program(body));
        assert!(
            errors.len() == 1
                && errors[0].contains("its column `?x` is typed at `Box`'s parameter `T`")
                && errors[0].contains("write `:- SortDomainFill[T = T]` on the provision"),
            "{body}: one error naming the condition to write, got {errors:#?}"
        );
    }
}

/// A TYPE VARIABLE OF THE RULE'S OWN, written (`pick[U]`), is refused at load with the condition
/// written: a call through `Pick` fixes `Box`'s `T` and no other type. FAILS under [V]: the
/// program loads.
///
/// THE CONTROL: a column that writes no type has none (proposal 060), whatever its body gives it,
/// on a line and in a conditional block. Both loads were refused until WI-20261221-KRBX3.
#[test]
fn a_column_with_a_type_variable_of_its_own_is_refused() {
    let body = "    rule pick[U](?x: Box[T = U]) :- ?x <=> nobox\n    provides Pick[T = Box[T = T]] :- SortDomain[T = T]\n";
    let errors = load_errors_of(&refused_program(body));
    assert!(
        errors.len() == 1
            && errors[0].contains("has a type variable of `pick`'s own")
            && errors[0].contains("as `?x: Box[T]`"),
        "one error naming the type to write, got {errors:#?}"
    );
    for (body, answer) in [
        ("    rule pick(?x) :- ?x <=> nobox\n    provides Pick[T = Box[T = T]] :- SortDomain[T = T]\n", "nobox"),
        (
            "    provides Pick[T = Box[T = T]] :- Pick[T = T], SortDomain[T = T] where\n      rule pick(?x) :- Pick[T].pick(?y), ?x <=> box(v: ?y)\n    end\n",
            "box(v: b)",
        ),
    ] {
        assert_eq!(definite(&refused_program(body), "s3b.member.refused.q"), [answer], "{body}");
    }
}

/// NO CONDITION AT A GOAL'S TYPE: a goal that needs the `SortDomain` at `Box`'s parameter (a
/// written `SortDomain[T = T]`, which a rule that gives `el` a value at `T` writes since proposal
/// 077.1 stage 3), on a provision that states
/// none; and a written `SortDomain[T = Option[T = T]]`, whose domain the rule takes whole, on a
/// provision that states it at `T` alone. Refused at load, naming the line to write. FAILS under
/// [G] and under [N]: the first program loads (the test stops there). The controls are `GOAL`'s
/// programs, which write the conditions and answer (`a_goals_domain_is_read_from_the_condition`).
#[test]
fn a_goals_domain_needs_the_condition() {
    for (body, at) in [
        (
            "    rule pick(?x: Box[T]) :- SortDomain[T = T], Wrap[T = T].el(?y), ?x <=> box(v: ?y)\n    provides Pick[T = Box[T = T]]\n",
            "T",
        ),
        (
            "    rule pick(?x: Box[T]) :- SortDomain[T = Option[T = T]], ?x <=> nobox\n    provides Pick[T = Box[T = T]] :- SortDomain[T = T]\n",
            "Option[T = T]",
        ),
    ] {
        let errors = load_errors_of(&refused_program(body));
        assert!(
            errors.len() == 1
                && errors[0].contains(&format!("a goal of it needs the `SortDomain` at `{at}`"))
                && errors[0].contains(&format!("write `:- SortDomain[T = {at}]` on the provision")),
            "{body}: one error, naming the condition to write, got {errors:#?}"
        );
    }
}

/// A PROVIDER'S RULE WRITES A COLUMN'S TYPE only where the declaration of the spec's rule writes
/// one (user, 2027-01-01). A goal on the rule reads the declaration. So with no type there, `seven`
/// passed `7` on, and nothing tested it at `Can`: the query answered `7`. Refused at load, on a
/// line and in a block, and for `fill`, which the library declares with no type. Fails with
/// `typing::unproved_values::refuse_undeclared_column_types` out: the three load.
///
/// CONTROLS: with the type in both, `seven` is refused at its own goal, and a typed `any` lists the
/// values; with the type in neither, the program loads.
#[test]
fn a_column_type_is_written_in_the_declaration_first() {
    let program = |declared: &str, can: &str, rest: &str| {
        format!(
            "namespace s3b.member.declared
  import anthill.reflect.{{SortDomainFill}}
  sort Colour
    entity red
    entity green
  end
  sort Pick[T]
    rule pick({declared})
  end
  sort Can
    entity can(v: Colour)
    {can}
  end
  fact src(7)
  {rest}
end
"
        )
    };
    let block = "provides Pick[Can] where\n      rule pick(?x: Can) :- true\n    end";
    let line = "rule pick(?x: Can) :- true\n    provides Pick[Can]";
    let fill = "provides SortDomainFill[Can] where\n      rule fill(?x: Can) :- ?x <=> can(red)\n    end";
    let seven = "rule seven(?x) :- src(?x), Pick[Can].pick(?x)";
    for (can, spec) in [(block, "Pick"), (line, "Pick"), (fill, "SortDomainFill")] {
        let errors = load_errors_of(&program("?x", can, if spec == "Pick" { seven } else { "" }));
        assert!(
            errors.len() == 1
                && errors[0].contains("writes the type `Can` for its column `?x`")
                && errors[0].contains(&format!("and `{spec}` declares")),
            "{can}: one error naming the declaration, got {errors:#?}"
        );
    }
    for can in [block, line] {
        let errors = load_errors_of(&program("?x: T", can, seven));
        assert!(
            errors.len() == 1 && errors[0].contains("whose type is proven, a `Can`") && errors[0].contains("comes from the rule's own head"),
            "{can}: refused at the goal of `seven`, got {errors:#?}"
        );
        let any = program("?x: T", can, "rule any(?x: Can) :- Pick[Can].pick(?x)");
        assert_eq!(definite(&any, "s3b.member.declared.any"), ["can(v: red)", "can(v: green)"], "{can}");
    }
    let neither = "provides Pick[Can] where\n      rule pick(?x) :- ?x <=> can(red)\n    end";
    let any = program("?x", neither, "rule any(?x) :- Pick[Can].pick(?x)");
    assert_eq!(definite(&any, "s3b.member.declared.any"), ["can(v: red)"]);
}

/// ... AND THE RULE HAS THE TYPES OF ITS DECLARATION (user, 2027-01-01). A type that it leaves out
/// is the declared one, so a value that comes from an untyped goal is tested at it; another type is
/// refused. Without the first (`write_declared_column_types`) the query `any` answered `7`, and
/// over `Box[E]` no requirement was asked; without the second (`is_the_declared_type`) the three
/// programs of `other` loaded. CONTROL: the declared type written again gives the same answers.
#[test]
fn a_providers_rule_has_the_types_of_its_declaration() {
    let program = |sort: &str, of: &str| {
        format!(
            "namespace s3b.member.types
  import anthill.prelude.{{Int64, List}}
  import anthill.reflect.{{SortDomain}}
  sort Colour
    entity red
    entity green
  end
  sort Pick[T]
    rule pick(?x: T, ?l: List[T])
  end
  rule isRed(?c: Colour) :- ?c <=> red
  fact raw(can(red))
  fact raw(7)
  sort Can
    entity can(v: Colour)
  end
  {sort}
  rule any(?x: {of}) :- Pick[{of}].pick(?x, ?)
end
"
        )
    };
    let can = |rule: &str| {
        let sort = format!("sort P\n    provides Pick[Can] where\n      rule {rule}\n    end\n  end");
        program(&sort, "Can")
    };
    let boxed = |condition: &str, rule: &str| {
        let sort = format!(
            "sort Box[E]\n    entity box(v: E)\n    provides Pick[Box[E]]{condition} where\n      \
             rule {rule}\n    end\n  end\n  fact part(box(?))\n  fact part(red)"
        );
        program(&sort, "Box[Colour]")
    };
    let given = " :- SortDomain[E]";
    for head in ["pick(?x, ?l)", "pick(?x: Can, ?l)", "pick(?x, ?l: List[Can])", "pick(?x: Can, ?l: List[Can])"] {
        let any = can(&format!("{head} :- raw(?x), ?l <=> [?x]"));
        assert_eq!(definite(&any, "s3b.member.types.any"), ["can(v: red)"], "{head}");
    }
    for head in ["pick(?x, ?l)", "pick(?x: Box[E], ?l: List[Box[E]])"] {
        let any = boxed(given, &format!("{head} :- SortDomain[E], part(?x), ?l <=> []"));
        assert_eq!(definite(&any, "s3b.member.types.any"), ["box(v: red)", "box(v: green)"], "{head}");
        let errors = load_errors_of(&boxed("", &format!("{head} :- part(?x), ?l <=> []")));
        assert!(
            !errors.is_empty() && errors.iter().all(|e| e.contains("SortDomain")),
            "{head}: a value is tested at `E`, got {errors:#?}"
        );
    }
    let other = [
        (can("pick(?x: Colour, ?l) :- isRed(?x), ?l <=> []"), "expected Can, got Colour"),
        (can("pick(?x, ?l: List[Colour]) :- ?x <=> can(red), ?l <=> []"), "expected List[T = Can], got List[T = Colour]"),
        (boxed(given, "pick(?x: Box[Int64], ?l) :- ?x <=> box(1), ?l <=> []"), "got Box[E = Int64]"),
    ];
    for (text, says) in other {
        let errors = load_errors_of(&text);
        assert!(errors.iter().any(|e| e.contains(says)), "{text}: {says}, got {errors:#?}");
    }
}
