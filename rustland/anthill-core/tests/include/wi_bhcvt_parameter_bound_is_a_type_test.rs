//! WI-20261005-BHCVT — a rule head's sigil-free parameter bound (`x: T`, kernel-language.md
//! §5.3, "The parameter form") is lowered as the type it writes — a name's, a bracket's, a
//! member's read off one — by the door that lowers the `?x: T` spelling's annotation, so the
//! two are one form: an argument binds the parameter it
//! takes and one that takes none is refused where it is written and not built, a positional is
//! keyed, a declared default filled, a value written by name kept (`N = 3`), a type alias read
//! through at any depth; and a constructor after the `:` — its name, or a bracket applying it —
//! is its type (§8.2). A call builds a value and stays a named argument.
//!
//! Before, the bound was converted as a TERM, at the depth of a clause's instance claim, which
//! nothing fits, with the term walk's own readings of what a type door reads. MEASURED on
//! 3bf56e41: `rule p(x: Buf[W = Int64]) :- q(x)` loaded clean and answered nothing where `?x:
//! Buf[W = Int64]` is refused; `x: Buf[Int64]` answered nothing where `?x: Buf[Int64]` answers
//! `buf(v: 1)`; `x: IntBuf[N = Bool]` answered every row of `q` with a residual `domain(…,
//! IntBuf[N = Bool])`; `x: List[T = IntBuf[N = Bool]]` was refused, "`IntBuf` … declares no
//! type parameters"; `x: Buf[Int64, N = 3]` was refused, "unresolved name '3'"; `x:
//! Buf.buf[T = Int64]` and `x: Colour.red` were named arguments over a constant `x`; `x:
//! Buf[T = Int64].T` was refused as a companion receiver.
//!
//! WHICH ROWS FAIL WITH THE CHANGE BACKED OUT — measured with each part switched off alone in
//! one build, over this file:
//!
//!   * the applied bound converted as a term again (`convert_term`, then its aliases read) →
//!     every row but [`a_well_formed_bound_filters`] and [`a_constructor_is_its_type`];
//!   * a call taken for a type (the call exclusion in `parse_arg_names_a_sort` taken out) →
//!     [`a_constructor_is_its_type`]: its `x: Option.some(1)` is lowered as a bound, and the
//!     load panics on a bracket that writes no type;
//!   * a constructor not taken for a type (`parse_arg_is_constructor_type` answering `false`)
//!     → [`a_constructor_is_its_type`], and nothing else.
//!   * a member read off a bracket given no type reading (`convert_paren_less_citation`
//!     recording none) → [`a_member_read_off_a_bracket_is_its_type`], refused as a companion
//!     receiver, and [`an_open_member_is_refused_not_a_crash`]'s sigil-free entry;
//!   * a member asked of the sort an alias stands for no more (`parse_arg_is_bracket_member_type`
//!     answering `false`) → [`a_member_read_off_a_bracket_is_its_type`], at `IntBuf[N =
//!     Bool].T`: a member of the sort itself is a type parameter by its dotted name;
//!   * a structural type form completed as a sort (`expand_unwritten_type_params` without its
//!     `TypeExtractor` arm) → [`an_open_member_is_refused_not_a_crash`], which panics.
//!   * a bare or dotted name minted as a sort reference again, as the bound's name arm did →
//!     [`an_open_member_is_refused_not_a_crash`]: `x: Buf.N` loads as `domain(?x, N)`, which
//!     matches nothing;
//!   * an annotation whose type is a value let through (`annotation_type_to_value`'s check
//!     taken out) → [`a_value_is_no_type`];
//!   * a `FieldInfo` record read by its type's carrier, a variable refused (`field_info_value`
//!     taking a term or an occurrence only) → [`a_value_is_no_type`] and
//!     [`an_open_member_is_refused_not_a_crash`], each by a panic.
//!
//!   PASSES EITHER WAY, by design: [`a_well_formed_bound_filters`], the control the refusals and
//!   the answers are read against.

use anthill_core::eval::Value;
use anthill_core::kb::node_occurrence::value_to_term;
use anthill_core::kb::KnowledgeBase;
use anthill_core::persistence::print::TermPrinter;

use crate::common::{load_errors_of, load_kb_with, query_unary};

/// The sorts and the table the rows filter. `q` holds a value of each instance a bound below
/// tells apart.
const DECLS: &str = "  sort Buf\n    sort T = ?\n    sort N = ?\n    entity buf(v: T)\n  end\n  \
                     sort IntBuf = Buf[T = Int64]\n  sort D[A, B = Int64]\n    entity dd(a: A, b: \
                     B)\n  end\n  rule q(?x)\n  fact q(buf(v: 1))\n  fact q(buf(v: \"s\"))\n  fact \
                     q([buf(v: 1)])\n  fact q([buf(v: \"s\")])\n  fact q(Option.some(1))\n  fact \
                     q(Option.some(\"s\"))\n  fact q(dd(a: \"s\", b: 1))\n  fact q(dd(a: \"s\", b: \
                     true))\n  fact q([dd(a: \"s\", b: 1)])\n  fact q([dd(a: \"s\", b: true)])\n";

/// A program in `test.<ns>` with the rows' declarations and `rule`.
fn program(ns: &str, rule: &str) -> String {
    format!(
        "namespace test.{ns}\n  import anthill.prelude.{{Int64, String, Bool, List, Option, Eq}}\n\
         {DECLS}  {rule}\nend\n"
    )
}

/// `rule p(x: <bound>) :- q(x)` and its sigil twin, `rule p(?x: <bound>) :- q(?x)`.
fn both_spellings(bound: &str) -> [(&'static str, String); 2] {
    [
        ("sigil-free", format!("rule p(x: {bound}) :- q(x)")),
        ("sigil", format!("rule p(?x: {bound}) :- q(?x)")),
    ]
}

/// Every answer of `test.<ns>.p(?z)`, rendered, sorted; one the search leaves conditional is
/// marked so.
fn answers(ns: &str, rule: &str) -> Vec<String> {
    let mut kb = load_kb_with(&program(ns, rule));
    let found = query_unary(&mut kb, &format!("test.{ns}.p"));
    let mut rendered: Vec<String> = found
        .into_iter()
        .map(|(v, definite)| {
            let text = render(&mut kb, &v);
            if definite { text } else { format!("{text} (conditional)") }
        })
        .collect();
    rendered.sort();
    rendered
}

/// [`answers`], the query written at `at`: a bound that leaves a parameter of `Buf` open (its
/// phantom `N`, a `?`) leaves it to `p`'s citation, which a query fixes by writing it (060.1 §9;
/// 077 S3.5c — a bare `p(?z)` there is refused where it is asked, as a file refuses it). `at` is
/// written in the program's names, `Buf` for `test.<ns>.Buf` ([`qualified`]).
fn answers_at(ns: &str, rule: &str, at: &str) -> Vec<String> {
    let mut kb = load_kb_with(&program(ns, rule));
    let at = qualified(ns, at);
    let found = crate::common::pattern_unary(&mut kb, &format!("test.{ns}.p(?z: {at})"));
    let mut rendered: Vec<String> = found
        .into_iter()
        .map(|(v, definite)| {
            let text = render(&mut kb, &v);
            if definite { text } else { format!("{text} (conditional)") }
        })
        .collect();
    rendered.sort();
    rendered
}

/// `ty` with each name of the program's and the prelude's written in full, as a query writes it.
fn qualified(ns: &str, ty: &str) -> String {
    fn flush(ns: &str, word: &mut String, out: &mut String) {
        match word.as_str() {
            "Buf" | "IntBuf" => out.push_str(&format!("test.{ns}.{word}")),
            "Int64" | "String" | "Bool" | "List" | "Option" => out.push_str(&format!("anthill.prelude.{word}")),
            _ => out.push_str(word),
        }
        word.clear();
    }
    let mut out = String::new();
    let mut word = String::new();
    for c in ty.chars() {
        if c.is_alphanumeric() || c == '_' {
            word.push(c);
        } else {
            flush(ns, &mut word, &mut out);
            out.push(c);
        }
    }
    flush(ns, &mut word, &mut out);
    out
}

fn render(kb: &mut KnowledgeBase, v: &Value) -> String {
    let t = value_to_term(kb, v).expect("an answer of `p` has a term");
    TermPrinter::new(kb).print_term(t)
}

/// THE TICKET'S HEADS: a name the sort does not declare, an over-application, a parameter
/// bound twice, and the same name one bracket down. Each is refused once, in both spellings,
/// with one message.
#[test]
fn the_tickets_heads_are_refused_where_written_once() {
    for (tag, bound, says) in [
        ("undeclared", "Buf[W = Int64]", "has no type parameter named 'W' — it declares type parameter(s) T, N"),
        (
            "over",
            "Buf[Int64, 3, Bool]",
            "is over-applied: 3 positional type argument(s) but only 2 declared type parameter(s) left to bind",
        ),
        ("twice", "Buf[T = Int64, T = Int64]", "binds the type parameter 'T' more than once"),
        ("nested", "List[T = Buf[W = Int64]]", "has no type parameter named 'W'"),
        (
            "ctor",
            "Buf.buf[W = Int64]",
            "`test.bhcvtctor.Buf.buf` has no type parameter named 'W' — its sort `test.bhcvtctor.Buf` declares",
        ),
    ] {
        for (spelling, rule) in both_spellings(bound) {
            let errs = load_errors_of(&program(&format!("bhcvt{tag}"), &rule));
            assert_eq!(errs.len(), 1, "{spelling} `{bound}`: one report: {errs:#?}");
            assert!(
                errs[0].contains("invalid type argument: `test.bhcvt") && errs[0].contains(says),
                "{spelling} `{bound}`: the type position's message: {errs:#?}"
            );
        }
    }
}

/// A MISFIT IS NOT BUILT: refused where it is written, naming the constructor it is written on
/// as the type position does, and left out of the type, so no later report carries it. `q`
/// holds only a `Buf`, so the `List` bound is refused again by the typer, which prints the
/// bound as built.
#[test]
fn a_misfit_is_refused_once_and_not_built() {
    for (bound, says) in [
        (
            "List[T = Option.some[Zork = Int64]]",
            "`anthill.prelude.Option.some` has no type parameter named 'Zork' — its sort \
             `anthill.prelude.Option` declares type parameter(s) T",
        ),
        ("List[T = Buf[Zork = Int64]]", "`test.bhcvtmisfit.Buf` has no type parameter named 'Zork'"),
    ] {
        for (spelling, rule) in both_spellings(bound) {
            let errs = load_errors_of(&format!(
                "namespace test.bhcvtmisfit\n  import anthill.prelude.{{Int64, List, Option}}\n  sort \
                 Buf\n    sort T = ?\n    entity buf(v: T)\n  end\n  rule q(?x)\n  fact q(buf(v: \
                 1))\n  {rule}\nend\n"
            ));
            let naming: Vec<&String> = errs.iter().filter(|e| e.contains("Zork")).collect();
            assert_eq!(naming.len(), 1, "{spelling} `{bound}`: one report names the misfit: {errs:#?}");
            assert!(naming[0].contains(says), "{spelling} `{bound}`: {errs:#?}");
            assert!(
                errs.iter().any(|e| e.contains("type mismatch")),
                "{spelling} `{bound}`: the typer prints the bound as built: {errs:#?}"
            );
        }
    }
}

/// A CONSTRUCTOR after the `:` — its name, or a bracket applying it — is that constructor's
/// type (§5.3, §8.2), so `x` is a parameter bounded by it, as `?x` is: over `:- true` the
/// clause has one column, and `p(?z)` one answer, left waiting on the bound in both
/// spellings. Before, the sigil-free `x` was a constant and `p(?z)` answered nothing. Whether
/// the bound keeps `buf(v: 1)` is the constructor's own domain, which neither spelling decides
/// yet (WI-20260925-SHED7's `SortDomain` per entity).
///
/// A CALL builds a value, so `x: Option.some(1)` stays a named argument, and `p(?z)` has no
/// column to answer. That half passes either way, by design: it is the fence.
#[test]
fn a_constructor_is_its_type() {
    for bound in [
        "Buf.buf[T = Int64]",
        "Buf.buf[Int64]",
        "Option.some[T = Int64]",
        "Buf.buf",
        "Option.none",
    ] {
        for (spelling, rule) in both_spellings(bound) {
            let rule = rule.replace(":- q(x)", ":- true").replace(":- q(?x)", ":- true");
            let mut kb = load_kb_with(&program("bhcvtctorty", &rule));
            let found = query_unary(&mut kb, "test.bhcvtctorty.p");
            assert_eq!(found.len(), 1, "{spelling} `{bound}`: one answer: {found:?}");
            assert!(!found[0].1, "{spelling} `{bound}`: left waiting on the bound");
        }
    }
    let mut kb = load_kb_with(&program("bhcvtctorcall", "rule p(x: Option.some(1)) :- true"));
    assert_named_argument(&mut kb, "bhcvtctorcall", "x", "a call is a datum");
    // A call whose head names a SORT (`Leaf` is its own entity) builds a value too.
    let mut kb = load_kb_with(
        "namespace test.bhcvtleaf\n  import anthill.prelude.String\n  sort Leaf\n    entity \
         Leaf(name: String)\n  end\n  rule p(c: Leaf(name: \"tip\")) :- true\nend\n",
    );
    assert_named_argument(&mut kb, "bhcvtleaf", "c", "a sort-headed call is a datum");
}

/// The clause `p(<label>: …) :- true` holds `label` as a NAMED ARGUMENT, and has no positional
/// column: `p(?r)` is refused where it is read, as a rule body's `p(?r)` is (077 S3.5c item 6),
/// and `p(<label>: ?v)` answers once, the argument's value. Before item 6 `p(?r)` answered
/// nothing.
fn assert_named_argument(kb: &mut KnowledgeBase, ns: &str, label: &str, what: &str) {
    let refusals = crate::common::query_pattern_refusals(kb, &format!("test.{ns}.p(?r)"));
    let shape = format!("needs a term a clause of `test.{ns}.p` can match (0 positional + `{label}`)");
    assert!(
        refusals.iter().any(|r| r.contains(&shape)),
        "{what}: `p(?r)` finds no column, refused where it is read: {refusals:#?}"
    );
    let held = crate::common::query_pattern_term(kb, &format!("test.{ns}.p({label}: ?v)"));
    assert_eq!(
        kb.resolve_typed(&held, &anthill_core::kb::resolve::ResolveConfig::default()).len(),
        1,
        "{what}: the value is the named argument `{label}`'s"
    );
}

/// A MEMBER READ OFF A BRACKET is the type it names at the bracket's arguments (§5.4), as a
/// type position reads it: `List[T = Buf[T = Int64]].T` is `Buf[T = Int64]`, through an alias
/// too. Before, the sigil-free spelling was refused, "a companion receiver's type bracket is not
/// read here".
#[test]
fn a_member_read_off_a_bracket_is_its_type() {
    for bound in ["List[T = Buf[T = Int64]].T", "List[T = IntBuf[N = Bool]].T"] {
        for (spelling, rule) in both_spellings(bound) {
            assert_eq!(
                answers_at("bhcvtmember", &rule, "Buf[T = Int64, N = Bool]"),
                vec!["buf(v: 1)"],
                "{spelling} `{bound}`"
            );
        }
    }
    // At the bound's top level, through an alias: `IntBuf[N = Bool].T` is `Int64`.
    for (spelling, rule) in both_spellings("IntBuf[N = Bool].T") {
        let mut kb = load_kb_with(&format!(
            "namespace test.bhcvtmemberalias\n  import anthill.prelude.{{Int64, String, Bool}}\n  \
             sort Buf\n    sort T = ?\n    sort N = ?\n    entity buf(v: T)\n  end\n  sort IntBuf \
             = Buf[T = Int64]\n  rule q(?x)\n  fact q(5)\n  fact q(\"s\")\n  {rule}\nend\n"
        ));
        let found = query_unary(&mut kb, "test.bhcvtmemberalias.p");
        let rendered: Vec<String> = found.iter().map(|(v, _)| render(&mut kb, v)).collect();
        assert_eq!(rendered, vec!["5"], "{spelling}: the `Int64` row");
        assert!(found.iter().all(|(_, definite)| *definite), "{spelling}: definite");
    }
}

/// A MEMBER THE BRACKET LEAVES OPEN, and a sort's member named without its arguments, is
/// refused as a type the clause cannot check a value at, in both spellings. Before, `?x:
/// Buf.N` and `?x: Buf[T = Int64].N` crashed the loader (`make_parameterized_type` handed the
/// rigid projection `Buf.N` as a sort to complete).
#[test]
fn an_open_member_is_refused_not_a_crash() {
    for bound in ["Buf[T = Int64].N", "Buf.N"] {
        for (spelling, rule) in both_spellings(bound) {
            let errs = load_errors_of(&program("bhcvtopen", &rule));
            assert!(
                errs.iter().any(|e| e.contains("expected a well-formed type projection")),
                "{spelling} `{bound}`: {errs:#?}"
            );
        }
    }
    // A member its bracket leaves open at a parameter and at a field: the refusal's type rides
    // a variable, which the records of both read as they read any other carrier.
    for (tag, decl) in [
        ("param", "  operation g(x: Q[B = Int64].L) -> Int64 = 1"),
        ("field", "  sort Hold\n    entity h(f: Q[B = Int64].L)\n  end"),
    ] {
        let errs = load_errors_of(&format!(
            "namespace test.bhcvtopen{tag}\n  import anthill.prelude.{{Int64, List}}\n  sort Q\n    \
             sort A = ?\n    sort B = ?\n    sort L = List[T = A]\n  end\n{decl}\nend\n"
        ));
        assert_eq!(errs.len(), 1, "{tag}: one report: {errs:#?}");
        assert!(errs[0].contains("`Q[…].L` names no type here"), "{tag}: {errs:#?}");
    }
}

/// A VALUE IS NO TYPE: an annotation takes a name's type reading, and its data reading only
/// where it has none (§4.4) — an operation, a rule, a const, a parameter — which stands in a
/// type only as a bracket's argument. Refused once, in every position an annotation is
/// written. Before, each loaded or was refused only by the mismatch the value then made.
///
/// The sigil-free `x: Buf.tag` is no parameter at all — `Buf.tag` names no type, so `x:` is a
/// named argument holding the operation (§5.3) — and loads: the fence.
#[test]
fn a_value_is_no_type() {
    let decls = "  sort Buf\n    sort T = ?\n    entity buf(v: T)\n    operation tag() -> Int64 = \
                 1\n  end\n  sort Wrap\n    sort T = ?\n    rule dom(?x: T) :- true\n  end\n  \
                 const c0: Int64 = 3\n  rule q(?x)\n  fact q(1)\n";
    for (tag, decl, name) in [
        ("bound", "rule p(?x: Buf.tag) :- q(?x)", "Buf.tag"),
        ("member", "rule p(?x: Buf[T = Int64].tag) :- q(?x)", "Buf.tag"),
        ("rule", "rule p(?x: Wrap.dom) :- q(?x)", "Wrap.dom"),
        ("konst", "rule p(?x: c0) :- q(?x)", "c0"),
        ("param", "operation g(x: Buf.tag) -> Int64 = 1", "Buf.tag"),
        ("result", "operation g(x: Int64) -> Buf.tag = x", "Buf.tag"),
        ("field", "entity e(f: Buf.tag)", "Buf.tag"),
        ("const", "const k: Buf.tag = 1", "Buf.tag"),
        ("let", "operation g(x: Int64) -> Int64 =\n    let y: c0 = x\n    y", "c0"),
        ("byparam", "operation g(x: Int64, y: x) -> Int64 = 1", "x"),
        ("binder", "operation g(x: Int64) -> Int64 =\n    let f = lambda(y: c0) -> y\n    1", "c0"),
    ] {
        let errs = load_errors_of(&format!(
            "namespace test.bhcvtvalue{tag}\n  import anthill.prelude.Int64\n{decls}  {decl}\nend\n"
        ));
        assert_eq!(errs.len(), 1, "{tag}: one report: {errs:#?}");
        assert!(
            errs[0].contains(&format!("`{name}` names no type here: it is a value")),
            "{tag}: {errs:#?}"
        );
    }
    // A namespace is no value, and is said to be what it is.
    let errs = load_errors_of(
        "namespace test.bhcvtvaluens\n  import anthill.prelude.Int64\n  operation g(x: \
         anthill.prelude) -> Int64 = 1\nend\n",
    );
    assert_eq!(errs.len(), 1, "namespace: one report: {errs:#?}");
    assert!(errs[0].contains("`anthill.prelude` names no type here: it is a namespace"), "{errs:#?}");
    let mut kb = load_kb_with(&format!(
        "namespace test.bhcvtvaluefence\n  import anthill.prelude.Int64\n{decls}  rule p(x: Buf.tag) \
         :- true\nend\n"
    ));
    assert_named_argument(&mut kb, "bhcvtvaluefence", "x", "a named argument");
}

/// THE CONTROL: a bound that fits answers the rows of its instance and no other, in both
/// spellings.
#[test]
fn a_well_formed_bound_filters() {
    for (bound, at, rows) in [
        ("Buf[T = Int64]", "Buf[T = Int64, N = Bool]", vec!["buf(v: 1)"]),
        ("Buf[T = String]", "Buf[T = String, N = Bool]", vec!["buf(v: \"s\")"]),
        ("List[T = Buf[T = Int64]]", "List[T = Buf[T = Int64, N = Bool]]", vec!["[buf(v: 1)]"]),
        ("IntBuf", "IntBuf[N = Bool]", vec!["buf(v: 1)"]),
    ] {
        for (spelling, rule) in both_spellings(bound) {
            assert_eq!(answers_at("bhcvtwell", &rule, at), rows, "{spelling} `{bound}`");
        }
    }
}

/// A POSITIONAL ARGUMENT binds the next parameter no name took, at the bound's top level and
/// one bracket down; a `?` there leaves its slot open. Before, the sigil-free spelling kept the
/// positional, which no value's type has, and answered nothing.
#[test]
fn a_positional_argument_binds_the_parameter_it_takes() {
    for (bound, rows) in [
        ("Buf[Int64, Bool]", vec!["buf(v: 1)"]),
        ("Buf[String, N = Bool]", vec!["buf(v: \"s\")"]),
        ("Buf[Int64, N = 3]", vec!["buf(v: 1)"]),
        ("Option[Int64]", vec!["some(value: 1)"]),
    ] {
        for (spelling, rule) in both_spellings(bound) {
            assert_eq!(answers("bhcvtpos", &rule), rows, "{spelling} `{bound}`");
        }
    }
    // A bound that leaves a slot open leaves it to the citation, which the query writes; a `?`'s
    // slot is open at every type the query writes there.
    for (bound, at, rows) in [
        ("Buf[Int64]", "Buf[T = Int64, N = Bool]", vec!["buf(v: 1)"]),
        ("Buf[?]", "Buf[T = String, N = Bool]", vec!["buf(v: \"s\")"]),
        ("Buf[?]", "Buf[T = Int64, N = Bool]", vec!["buf(v: 1)"]),
        ("List[Buf[T = Int64]]", "List[T = Buf[T = Int64, N = Bool]]", vec!["[buf(v: 1)]"]),
        ("List[T = Buf[Int64]]", "List[T = Buf[T = Int64, N = Bool]]", vec!["[buf(v: 1)]"]),
    ] {
        for (spelling, rule) in both_spellings(bound) {
            assert_eq!(answers_at("bhcvtpos", &rule, at), rows, "{spelling} `{bound}` at `{at}`");
        }
    }
}

/// A PARAMETER THE BOUND LEAVES OUT takes its declared default, as in a type position: `D[A =
/// String]` is `D[A = String, B = Int64]`, and keeps the `dd` whose `b` is an `Int64`. Before,
/// the sigil-free spelling left `B` open and kept both.
#[test]
fn a_declared_default_is_filled() {
    for (bound, rows) in [
        ("D[A = String]", vec!["dd(a: \"s\", b: 1)"]),
        ("D[String]", vec!["dd(a: \"s\", b: 1)"]),
        ("List[T = D[String]]", vec!["[dd(a: \"s\", b: 1)]"]),
    ] {
        for (spelling, rule) in both_spellings(bound) {
            assert_eq!(answers("bhcvtdflt", &rule), rows, "{spelling} `{bound}`");
        }
    }
}

/// AN APPLIED ALIAS is the sort it stands for, with what it fixes, at the bound's top level and
/// one bracket down; a positional binds the parameter it leaves open, and binding again what it
/// fixes is refused once.
#[test]
fn an_applied_alias_is_the_sort_it_stands_for() {
    for (bound, rows) in [
        ("IntBuf[N = Bool]", vec!["buf(v: 1)"]),
        ("IntBuf[Bool]", vec!["buf(v: 1)"]),
        ("IntBuf[N = 3]", vec!["buf(v: 1)"]),
        ("List[T = IntBuf[N = Bool]]", vec!["[buf(v: 1)]"]),
    ] {
        for (spelling, rule) in both_spellings(bound) {
            assert_eq!(answers("bhcvtalias", &rule), rows, "{spelling} `{bound}`");
        }
    }
    for bound in ["IntBuf[T = String]", "List[T = IntBuf[T = String]]"] {
        for (spelling, rule) in both_spellings(bound) {
            let errs = load_errors_of(&program("bhcvtrebind", &rule));
            assert_eq!(errs.len(), 1, "{spelling} `{bound}`: one report: {errs:#?}");
            assert!(
                errs[0].contains("'test.bhcvtrebind.IntBuf' is a type alias that already binds `T` to `Int64`"),
                "{spelling} `{bound}`: {errs:#?}"
            );
        }
    }
}

/// A HEAD-INTRODUCED TYPE VARIABLE inside an applied bound still denotes its guard's bound
/// (WI-20260908-PW9A0), named and positional: the list whose element type provides `Summable`
/// is kept, and the query at the other is refused, nothing providing `Summable` at its element
/// (a query is typed where it is read, proposal 073 §6.2). The named half is PW9A0's row, now
/// lowered by the type door; the positional half answered nothing before.
#[test]
fn a_head_type_variable_inside_the_bound_still_resolves() {
    for bound in ["List[T = A]", "List[A]"] {
        for (spelling, param) in [("sigil-free", "a"), ("sigil", "?a")] {
            let src = format!(
                "namespace test.bhcvttvar\n  import anthill.prelude.{{Int64, Bool, Eq, List}}\n  sort \
                 Summable\n    sort T = ?\n    requires Eq[T]\n  end\n  rule src(?a)\n  fact \
                 src([1, 2])\n  fact src([true])\n  rule p[A]({param}: {bound}) :- src({param}), \
                 Summable[A]\nend\nnamespace anthill.prelude.Int64\n  import \
                 test.bhcvttvar.Summable\n  provides Summable[T = Int64]\nend\n"
            );
            let mut kb = load_kb_with(&src);
            assert_eq!(
                crate::common::pattern_hits(&mut kb, "test.bhcvttvar.p([1, 2])"),
                1,
                "{spelling} `{bound}`"
            );
            crate::common::assert_refused_naming(
                &crate::common::query_pattern_refusals(&mut kb, "test.bhcvttvar.p([true])"),
                &["Summable"],
                &format!("{spelling} `{bound}`"),
            );
        }
    }
}
