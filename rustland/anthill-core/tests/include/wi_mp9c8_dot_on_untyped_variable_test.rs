//! WI-20261105-MP9C8 — A DOT IN A GOAL WHOSE RECEIVER HAS NO TYPE IS REFUSED AT LOAD. A dot is
//! decided by the type of its receiver, never by its value, so nothing decided such a dot when the
//! goal ran: left standing, it was compared and bound as the text it is. `rule differ(?a, ?b) :-
//! ?a.id !== ?b.id` answered `true` for two products of one `id`, and a negation over such a rule
//! proved a falsehood.
//!
//! BACK-OUT, measured 2026-12-30, each part switched off alone:
//!   * `DotDispatchNoMatch { receiver_sort: None, .. }` put back into `undecidable_by_this_typer`
//!     (kb/typing/rule_dispatch.rs): every test here but `the_written_type_is_the_repair` fails,
//!     and the rows for such a dot in `wi1056`, `wi282`, `wi_a3fy2` and `wi_wf14z`;
//!   * `leave_dots_to_disagreements` (kb/typing/rules.rs): the dot on a value of some type is
//!     reported twice, and `wi_wf14z`'s `a_column_of_no_common_type_is_of_some_type` fails;
//!   * `is_built_at` (anthill-smt-gen, sort.rs), which lets a typed rule over an entity be read by
//!     the prover: `lf1s_proofs_read_the_launch_geometry_and_not_the_recursion` and
//!     `legacy_lf1_proofs_unchanged` of anthill-cli fail.
//!     Its boundary is `a_bound_that_admits_fewer_values_is_not_left_out` there.
//! `the_written_type_is_the_repair` passes either way: it is the control, that each refused
//! program answers once the type is written.

use crate::common::{load_errors_of, load_kb_with, one_definite_int, query_unary};

const PRODUCTS: &str = r#"
namespace mp9c8
  import anthill.prelude.{Int64, List, Bool}

  sort Product
    entity product(id: Int64, price: Int64)
    operation double(p: Product) -> Int64 = p.price * 2
  end

BODY
end
"#;

fn program(body: &str) -> String {
    PRODUCTS.replace("BODY", body)
}

/// (the case, the rules with `TYPE` where the repair writes a type, the dot refused, the answer of
/// `g(?r)` once the type is written). `LIST` is the same place over a list.
const CASES: &[(&str, &str, &str, i64)] = &[
    (
        "a field of a head variable",
        "  rule f(?p TYPE, ?r) :- ?r <=> ?p.id\n  \
           rule g(?r) :- f(product(id: 7, price: 2), ?r)",
        "?p.id",
        7,
    ),
    (
        "an operation's call",
        "  rule f(?p TYPE, ?r) :- ?r <=> ?p.double()\n  \
           rule g(?r) :- f(product(id: 7, price: 2), ?r)",
        "?p.double",
        4,
    ),
    (
        "inside a value",
        "  rule f(?p TYPE, ?r) :- [?r] <=> [?p.id]\n  \
           rule g(?r) :- f(product(id: 7, price: 2), ?r)",
        "?p.id",
        7,
    ),
    (
        "the variable of `some`",
        "  rule f(?ps LIST, ?r) :- (some ?p in ?ps: ?r <=> ?p.id)\n  \
           rule g(?r) :- f([product(id: 7, price: 2)], ?r)",
        "?p.id",
        7,
    ),
    (
        "the variable of `forall`",
        "  rule f(?ps LIST) :- (forall ?p in ?ps: ?p.id === 7)\n  \
           rule g(1) :- f([product(id: 7, price: 2)])",
        "?p.id",
        1,
    ),
    (
        "under a negation",
        "  rule f(?p TYPE) :- !(?p.id !== 7)\n  \
           rule g(1) :- f(product(id: 7, price: 2))",
        "?p.id",
        1,
    ),
    (
        "a variable another rule gives, whose column has no type",
        "  rule src(?p TYPE) :- true\n  \
           rule f(?p TYPE, ?r) :- src(?p), ?r <=> ?p.id\n  \
           rule g(?r) :- f(product(id: 7, price: 2), ?r)",
        "?p.id",
        7,
    ),
];

fn untyped(rules: &str) -> String {
    program(&rules.replace(" TYPE", "").replace(" LIST", ""))
}

fn typed(rules: &str) -> String {
    program(&rules.replace(" TYPE", ": Product").replace(" LIST", ": List[Product]"))
}

/// Each is one error, which names the dot and says that a type is the repair.
#[test]
fn a_dot_on_a_variable_with_no_type_is_refused() {
    for (case, rules, dot, _) in CASES {
        let errors = load_errors_of(&untyped(rules));
        assert!(
            errors.len() == 1
                && errors[0].contains(&format!("the dot `{dot}` cannot be read"))
                && errors[0].contains("Write one: `?x: T`"),
            "{case}: {errors:#?}"
        );
    }
    // A constraint's goal is typed as a rule's is.
    let errors = load_errors_of(&program(
        "  import anthill.prelude.PartialEq.{eq}\n  rule src(?q)\n  \
           constraint seven: eq(?p.id, 7) :- src(?p)",
    ));
    assert!(
        errors.len() == 1 && errors[0].contains("the dot `?p.id` cannot be read"),
        "a constraint: {errors:#?}"
    );
}

/// CONTROL, PASSES EITHER WAY: with the type written each of the same programs loads, and `g` has
/// the one answer that the values say.
#[test]
fn the_written_type_is_the_repair() {
    for (case, rules, _, answer) in CASES {
        let mut kb = load_kb_with(&typed(rules));
        assert_eq!(one_definite_int(&mut kb, "mp9c8.g"), Some(*answer), "{case}");
    }
    // The rule of the ticket: two products of one `id` do not differ in it, two of two do.
    let mut kb = load_kb_with(&program(
        "  rule differ(?a: Product, ?b: Product) :- ?a.id !== ?b.id\n  \
           rule same(1) :- differ(product(id: 1, price: 10), product(id: 1, price: 20))\n  \
           rule other(1) :- differ(product(id: 1, price: 10), product(id: 2, price: 10))",
    ));
    assert_eq!(query_unary(&mut kb, "mp9c8.same").len(), 0);
    assert_eq!(query_unary(&mut kb, "mp9c8.other").len(), 1);
}

/// In `?w.at.id` the dot on `?w` is the one with nothing to read: one error, at that dot.
#[test]
fn a_dot_under_a_dot_is_refused_once() {
    let errors = load_errors_of(&program(
        "  entity wrap(at: Product)\n  rule f(?w, ?r) :- ?r <=> ?w.at.id",
    ));
    assert!(
        errors.len() == 1 && errors[0].contains("the dot `?w.at` cannot be read"),
        "{errors:#?}"
    );
}

/// `Expr.dot_apply(receiver: …, name: …, args: nil)` in a goal IS the dot it spells, with one
/// reading: a receiver of a type that has no such member is refused as that dot is, and so is a
/// receiver with no type. In a rule's head it is a pattern, and matches.
#[test]
fn a_dot_written_as_the_kernel_spells_it_is_the_same_dot() {
    let goal = |receiver: &str| {
        load_errors_of(&format!(
            "namespace mp9c8k\n  import anthill.prelude.List.{{nil}}\n  \
               import anthill.reflect.{{Expr, NodeOccurrence}}\n  \
               rule f(?e, {receiver}) :- ?e <=> Expr.dot_apply(receiver: ?r, name: peek, args: nil)\nend\n"
        ))
    };
    let errors = goal("?r");
    assert!(
        errors.len() == 1 && errors[0].contains("the dot `?r.peek` cannot be read"),
        "{errors:#?}"
    );
    let errors = goal("?r: NodeOccurrence");
    assert!(
        errors.len() == 1 && errors[0].contains("NodeOccurrence.peek") && errors[0].contains("no such member"),
        "{errors:#?}"
    );
}
