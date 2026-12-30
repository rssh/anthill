//! WI-20261225-C0GK0 stage 5, proposal 077.1 §5 and kernel-language §8.1: A TYPE ARGUMENT LEFT OUT
//! IN A PARAMETER'S TYPE, AT ANY DEPTH, IS A TYPE PARAMETER of the nearest operation or function
//! type that has the parameter (the user, 2026-12-30). Over `sort Bag[T]`, `bags(bs: List[Bag])` is
//! `bags[A](bs: List[Bag[A]])`, one `A` for all bags of the list, and `f: (b: Bag) -> Int64` takes
//! every `Bag`. Before the stage each element had a type of its own, and `f` took `intBag(b:
//! Bag[Int64])`. AND A TYPE PARAMETER THAT ONLY AN EMPTY VALUE MEETS IS `Nothing` (§5.4, the user,
//! 2026-12-30): `bags([])` loads in both spellings.
//!
//! BACK-OUTS, each measured alone, and what fails here without it (2026-12-30):
//! - `open_operation_parameters` (load.rs): `a_list_of_two_kinds_…`, `a_providers_line_…`;
//! - `function_takes_less` (args.rs): `a_function_type_whose_parameter_…`, `two_parameters_…`;
//! - `binder_takes_less` (pattern.rs): `a_lambdas_parameter_that_projects_another_loads`;
//! - `function_field_expected`'s opening (arg_hints.rs): `a_function_in_a_field_…`;
//! - `NoValueStands` (slots.rs): `a_type_parameter_that_only_an_empty_value_…`, `a_requirement_at_…`;
//! - `bind_what_a_provider_says` (slots.rs): `a_providers_line_…`;
//! - `hint_declares_the_element`'s last line (constructor.rs): `a_list_of_two_kinds_is_refused_at_…`,
//!   its operation rows, and `a_call_of_a_function_parameter_…`; `expected_as_result` (subtype.rs):
//!   its `if` and `match` rows; `constrain_application`'s opened position (rule_constraints.rs):
//!   its fact and rule rows.
//! - `a_function_that_takes_one_type_…` fails without each of: `of_a_function` (sort_alias.rs), the
//!   tuple's arm of `function_takes_less`, and its call at a result (op_bodies.rs), at a constant
//!   (sorts.rs) and at a `let` (build.rs).
//! Controls, which pass either way: `a_sort_that_hides_the_type_…`, `a_type_parameter_that_a_value_…`.
//! The goals of a rule body are `wi_c0gk0_argument_left_out_test`'s.

use crate::common::load_errors_of;

const DECLS: &str = "
  sort Bag[T]
    entity bag(l: List[T])
  end
  operation join[T](bs: List[Bag[T]]) -> List[T] =
    match bs
      case nil() -> []
      case cons(bag(l), rest) -> List.append(l, join(rest))
  operation first[A](b: Bag[A]) -> Int64 = 1
  operation intBag(b: Bag[Int64]) -> Int64 = 1
";

fn program(body: &str) -> String {
    format!(
        "namespace c0gk0.par\n  import anthill.prelude.{{Bool, Function, Int64, List, Option, Stream}}\n  \
         import anthill.prelude.List.{{nil, cons}}\n  import anthill.prelude.Option.{{none, some}}\n{DECLS}{body}\nend\n"
    )
}

/// `body` loads, and its `go()` answers `want`.
fn answers(body: &str, want: i64) {
    assert_eq!(crate::common::run_int64(&program(body), "c0gk0.par.go"), Ok(want), "{body}");
}

/// `body` is refused with one error, which holds each of `tokens`.
fn refused(body: &str, tokens: &[&str]) {
    let errs = load_errors_of(&program(body));
    assert_eq!(errs.len(), 1, "{body}: {errs:#?}");
    for token in tokens {
        assert!(errs[0].contains(token), "{body}: no `{token}` in {errs:#?}");
    }
}

/// ONE TYPE FOR THE WHOLE LIST: a list literal of two kinds of bags is refused, the argument left
/// out, written `?` or written with a type parameter. Before, the first two loaded, and the body
/// joined `true` and `3` in one list. THE CONTROL is a list of one kind.
#[test]
fn a_list_of_two_kinds_of_bags_is_refused_in_each_spelling() {
    for sig in ["bags(bs: List[Bag])", "bags(bs: List[Bag[?]])", "bags[T](bs: List[Bag[T]])"] {
        let op = format!("  operation {sig} -> Int64 = List.length(join(bs))\n");
        refused(
            &format!("{op}  operation go() -> Int64 = bags([bag([true]), bag([3])])"),
            &["list.element 2 (collection-element-join)", "expected Bag[T = Bool], got Bag[T = Int64]"],
        );
        answers(&format!("{op}  operation go() -> Int64 = bags([bag([1]), bag([3])])"), 2);
    }
    refused(
        "  operation two(l: List[List]) -> Int64 = 1\n  operation go() -> Int64 = two([[true], [3]])",
        &["list.element 2 (collection-element-join)"],
    );
}

/// ONE TYPE IN A RESULT, A `let`, A CONSTANT, A FIELD, A FACT AND A RULE BODY TOO (the user,
/// 2026-12-30). Before, each of these loaded, and `join(two())` gave a `List[T]` that held `true`
/// and `3`. A list written out with `cons` is the literal, and so is one in another list or option.
/// THE CONTROLS: a list of one kind, an empty one, and an `if` whose two branches have two types,
/// for the operation chooses the type at each call.
#[test]
fn a_list_of_two_kinds_is_refused_at_each_declared_type() {
    let hold = "  sort Hold\n    entity hold(bs: List[Bag])\n  end\n";
    let join = "list.element 2 (collection-element-join)";
    for (body, token) in [
        ("  operation two() -> List[Bag] = [bag([true]), bag([3])]", join),
        ("  operation two() -> List[Bag[?]] = [bag([true]), bag([3])]", join),
        ("  operation two() -> List[Bag[?A]] = [bag([true]), bag([3])]", join),
        ("  operation two() -> List[List[Bag]] = [[bag([true])], [bag([3])]]", join),
        ("  operation two() -> List[Option[Bag]] = [some(bag([true])), some(bag([3]))]", join),
        ("  operation two() -> Int64 =\n    let xs: List[Bag] = [bag([true]), bag([3])]\n    1", join),
        ("  const two: List[Bag] = [bag([true]), bag([3])]", join),
        ("  operation two() -> Hold = hold([bag([true]), bag([3])])", join),
        ("  operation two() -> List[Bag] = cons(bag([true]), cons(bag([3]), nil))", "cons.tail"),
        ("  operation more(bs: List[Bag]) -> List[Bag] = cons(bag([3]), bs)", "cons.tail"),
        ("  operation two(c: Bool) -> List[Bag] = [if c then bag([true]) else bag([3]), bag([3])]", join),
        ("  operation two(o: Option[Int64]) -> List[Bag] =\n    [match o case none() -> bag([true]) case some(x) -> bag([x]), bag([3])]", join),
        ("  operation two(c: Bool) -> List[Bag] = cons(if c then bag([true]) else bag([3]), cons(bag([3]), nil))", "cons.tail"),
        ("  fact hold([bag([true]), bag([3])])", "cons.head"),
        ("  rule two(?h) :- ?h <=> hold([bag([true]), bag([3])])", "cons.head"),
    ] {
        refused(&format!("{hold}{body}"), &[token]);
    }
    for (body, want) in [
        ("  operation some2() -> List[Bag] = [bag([4]), bag([3])]\n  operation go() -> Int64 = List.length(join(some2()))", 2),
        ("  operation some0() -> List[Bag] = []\n  operation go() -> Int64 = List.length(join(some0()))", 0),
        ("  operation either(c: Bool) -> List[Bag] = if c then [bag([true])] else [bag([3])]\n  operation go() -> Int64 = List.length(join(either(true)))", 1),
        ("  operation one(c: Bool) -> List[Bag] = [if c then bag([true]) else bag([3])]\n  operation go() -> Int64 = List.length(join(one(true)))", 1),
        ("  fact hold([bag([true]), bag([false])])\n  fact hold([bag([3])])\n  fact hold([])\n  operation go() -> Int64 = 3", 3),
    ] {
        answers(&format!("{hold}{body}"), want);
    }
}

/// A FIELD KEEPS ITS MEANING (§5.2): `bag(l: List)` hides the element type, so one list holds bags of
/// two kinds. Loads before the stage too, by design.
#[test]
fn a_sort_that_hides_the_type_is_listed_with_two_kinds() {
    answers(
        "  sort Any\n    entity any(l: List)\n  end\n  operation anys(bs: List[Any]) -> Int64 = List.length(bs)\n  \
           operation go() -> Int64 = anys([any([true]), any([3])])",
        2,
    );
}

/// A FUNCTION TYPE'S PARAMETER TAKES EVERY TYPE: `both` calls `f` with a `Bag[Bool]` and a
/// `Bag[Int64]`, so `first[A]` is passed and `intBag` is refused, as an argument, in a list, and as
/// a lambda with a written type. `useF` calls its `f` with the bag it is given.
#[test]
fn a_function_type_whose_parameter_leaves_an_argument_out_takes_a_function_of_every_type() {
    let both = "  operation both(f: (b: Bag) -> Int64) -> Int64 = Int64.add(f(bag([true])), f(bag([3])))\n  \
                  operation all(fs: List[(b: Bag) -> Int64]) -> Int64 = List.length(fs)\n  \
                  operation useF(f: (b: Bag) -> Int64, x: Bag) -> Int64 = f(x)\n  operation go() -> Int64 = ";
    for (call, want) in [
        ("both(first)", 2),
        ("both(lambda (b) -> 4)", 8),
        ("both(lambda (b: Bag) -> 4)", 8),
        ("all([first])", 1),
        ("useF(first, bag([3]))", 1),
    ] {
        answers(&format!("{both}{call}"), want);
    }
    for call in ["both(intBag)", "all([intBag])", "useF(intBag, bag([3]))"] {
        refused(&format!("{both}{call}"), &["expected Bag -> Int64, got Bag[T = Int64] -> Int64"]);
    }
    refused(
        &format!("{both}both(lambda (b: Bag[Int64]) -> 4)"),
        &["both.f (op-arg)", "expected Bag -> Int64, got Bag[T = Int64] -> Int64"],
    );
}

/// AT EACH PLACE THAT CAN HOLD A FUNCTION, IN THE TWO SPELLINGS OF ITS TYPE: `(b: Bag) -> Int64` is
/// `Function[A = Bag, B = Int64, E = {}]` (kernel-language §4.4), and a function that takes a
/// `Bag[Int64]` alone is refused in an argument, a list, an option, a tuple, a field, a result, a
/// `let` and a constant. Before, `Function[…]` in an argument, and a lambda or a call in a tuple, a
/// result, a `let` and a constant, loaded. THE CONTROLS are the functions that take every `Bag`.
#[test]
fn a_function_that_takes_one_type_is_refused_at_each_place_in_both_spellings() {
    let places = [
        "  operation takes(f: TYPE) -> Int64 = 1\n  operation at() -> Int64 = takes(FN)",
        "  operation takes(fs: List[TYPE]) -> Int64 = 1\n  operation at() -> Int64 = takes([FN])",
        "  operation takes(o: Option[TYPE]) -> Int64 = 1\n  operation at() -> Int64 = takes(some(FN))",
        "  operation takes(p: (x: TYPE, y: Int64)) -> Int64 = 1\n  operation at() -> Int64 = takes((x: FN, y: 1))",
        "  sort Hold\n    entity hold(f: TYPE)\n  end\n  operation at() -> Hold = hold(FN)",
        "  operation at() -> TYPE = FN",
        "  operation at() -> (x: TYPE, y: Int64) = (x: FN, y: 1)",
        "  operation at() -> Int64 =\n    let f: TYPE = FN\n    1",
        "  const at: TYPE = FN",
    ];
    let ops = "  operation given() -> (b: Bag[Int64]) -> Int64 = intBag\n  \
                 operation givenAll() -> (b: Bag) -> Int64 = first\n  operation go() -> Int64 = 7\n";
    for place in places {
        for ty in ["(b: Bag) -> Int64", "Function[A = Bag, B = Int64, E = {}]"] {
            let body = |function: &str| format!("{ops}{}", place.replace("TYPE", ty).replace("FN", function));
            for function in ["intBag", "lambda (b: Bag[Int64]) -> 1", "given()"] {
                refused(&body(function), &["type mismatch in", "Bag[T = Int64] -> Int64"]);
            }
            for function in ["first", "lambda (b) -> 1", "lambda (b: Bag) -> 1", "givenAll()"] {
                answers(&body(function), 7);
            }
        }
    }
}

/// A CALL OF A PARAMETER that is a function holds its list to one type too, for each call: `f` may be
/// `bags`. Each refused literal loaded before (`hint_declares_the_element`).
#[test]
fn a_call_of_a_function_parameter_holds_a_list_to_one_type() {
    let two = "f([bag([true]), bag([3])])";
    refused(
        &format!("  operation call(f: (bs: List[Bag]) -> Int64) -> Int64 = {two}"),
        &["list.element 2 (collection-element-join)", "expected Bag[T = Bool], got Bag[T = Int64]"],
    );
    refused(
        &format!("  operation go() -> Int64 =\n    let f = lambda (bs: List[Bag]) -> List.length(bs)\n    {two}"),
        &["list.element 2 (collection-element-join)"],
    );
    let bags = "  operation bags(bs: List[Bag]) -> Int64 = List.length(join(bs))\n";
    for (params, call, want) in [
        ("bs: List[Bag]", "Int64.add(f([bag([true])]), f([bag([3]), bag([4])]))", 3),
        ("bs: List[Bag]", "f([])", 0),
    ] {
        answers(
            &format!("{bags}  operation call(f: ({params}) -> Int64) -> Int64 = {call}\n  operation go() -> Int64 = call(bags)"),
            want,
        );
    }
}

/// A FUNCTION THAT IS GIVEN A FUNCTION may use it at one type: `nest` gives `h` a function that takes
/// every `Bag`, and `h` calls it with a `Bag[Int64]`. With the slots under the inner parameter made
/// variables (`parameter_takes_less`), it is refused.
#[test]
fn a_function_that_takes_a_function_may_use_it_at_one_type() {
    answers(
        "  operation nest(f: (g: (b: Bag) -> Int64) -> Int64) -> Int64 = f(first)\n  \
           operation h(g: (b: Bag[Int64]) -> Int64) -> Int64 = Int64.add(g(bag([1])), 1)\n  operation go() -> Int64 = nest(h)",
        2,
    );
}

/// TWO PARAMETERS OF A FUNCTION TYPE LEAVE OUT TWO TYPES: `two[A, B]` is passed, and `same[A]`, which
/// takes two bags of one type, is refused.
#[test]
fn two_parameters_of_a_function_type_leave_out_two_types() {
    let ops = "  operation same[A](a: Bag[A], b: Bag[A]) -> Int64 = 1\n  operation two[A, B](a: Bag[A], b: Bag[B]) -> Int64 = 1\n  \
                 operation pair(f: (a: Bag, b: Bag) -> Int64) -> Int64 = f(bag([true]), bag([3]))\n  operation go() -> Int64 = ";
    answers(&format!("{ops}pair(two)"), 1);
    answers(&format!("{ops}pair(lambda (a: Bag, b: Bag) -> 1)"), 1);
    refused(&format!("{ops}pair(same)"), &["same.function-value (op-as-fn-value)"]);
    // By position where the names differ, as the call passes them.
    let named = "  operation other[A](x: Bag[A], y: Bag[A]) -> Int64 = 1\n";
    refused(&format!("{named}{ops}pair(other)"), &["other.function-value (op-as-fn-value)"]);
}

/// A LAMBDA'S PARAMETER READ OFF ANOTHER ONE takes what that one holds: `b: a.L` beside `a:
/// Wrap[Bag]` is a `Bag`. Loads before the stage too, by design; the comparison of the lambda's own
/// types must not refuse it.
#[test]
fn a_lambdas_parameter_that_projects_another_loads() {
    answers(
        "  sort Wrap[L]\n    entity wrap(l: L)\n  end\n  operation at(u: Bag) -> Int64 =\n    \
             let h = lambda (a: Wrap[Bag], b: a.L) -> 5\n    h(wrap(u), u)\n  operation go() -> Int64 = at(bag([3]))",
        5,
    );
}

/// WHAT A FIELD LEAVES OUT, whoever builds the value chooses, a function in it included: `strm(t: [1],
/// fn: len)` at `Strm[List[?]]`, whose `fn` takes a `T`. Loads before the stage too, by design.
#[test]
fn a_function_in_a_field_is_at_the_type_the_construction_chooses() {
    answers(
        "  sort Strm[T]\n    entity strm(t: T, fn: (x: T) -> Int64)\n  end\n  sort Hold\n    entity hold(s: Strm[List[?]])\n  end\n  \
           operation len(x: List[Int64]) -> Int64 = List.length(x)\n  operation mk() -> Hold = hold(s: strm(t: [1], fn: len))\n  \
           operation go() -> Int64 = match mk() case hold(_) -> 7",
        7,
    );
}

/// AN EMPTY VALUE MEETS EVERY TYPE: a type parameter that stands only in the element type of an empty
/// list, or of `none()`, is `Nothing`, written or left out, at one argument or two, in a tuple, and in
/// the type of the call's result; a row that stands so is the empty row. Without the rule each call
/// is refused, "expected a type for 'T', got unconstrained".
#[test]
fn a_type_parameter_that_only_an_empty_value_meets_is_nothing() {
    let ops = "  operation left(bs: List[Bag]) -> Int64 = List.length(join(bs))\n  \
                 operation written[T](bs: List[Bag[T]]) -> Int64 = List.length(join(bs))\n  \
                 operation len[T](l: List[T]) -> Int64 = List.length(l)\n  \
                 operation opt(o: Option[Bag]) -> Int64 = 0\n  \
                 operation two[T](a: List[Bag[T]], b: List[Bag[T]]) -> Int64 = 0\n  \
                 operation same[T](bs: List[Bag[T]]) -> List[Bag[T]] = bs\n  \
                 operation tup(p: (x: List[Bag], y: Int64)) -> Int64 = 0\n  \
                 operation row(ss: List[Stream[Int64]]) -> Int64 = List.length(ss)\n  \
                 operation rowOf[E](ss: List[Stream[Int64, E]]) -> Int64 = List.length(ss)\n  operation go() -> Int64 = ";
    for call in [
        "left([])", "left(nil)", "written([])", "written(nil)", "len(nil)", "opt(none())", "two([], [])",
        "len(same([]))", "tup((x: [], y: 1))", "row([])", "rowOf([])",
    ] {
        answers(&format!("{ops}{call}"), 0);
    }
    answers(&format!("{ops}let xs = []\n    left(xs)"), 0);
    // A default that a call takes is a value at every type.
    for sig in ["dflt(x: Int64, bs: List[Bag] = [])", "dflt[T](x: Int64, bs: List[Bag[T]] = [])"] {
        let op = format!("  operation {sig} -> Int64 = Int64.add(x, List.length(join(bs)))\n");
        for (call, want) in [("dflt(5)", 5), ("dflt(5, [])", 5), ("dflt(5, [bag([1])])", 6)] {
            answers(&format!("{op}  operation go() -> Int64 = {call}"), want);
        }
    }
}

/// AN OVERRIDE MAY LEAVE THE ARGUMENT OUT WHERE ITS SPEC WRITES IT, and the other way about: the
/// parameters that stand at one place are one, so `requires Rank[B]` is the spec's `Rank[X]`.
/// Paired by their order alone, `X` met `A`, and each was refused, "strengthens the precondition".
#[test]
fn an_override_may_spell_the_argument_otherwise_than_its_spec() {
    let rank = "  sort Rank[T]\n    operation rank(x: T) -> Int64\n  end\n  sort R1\n    provides Rank[Int64]\n    \
                  operation rank(x: Int64) -> Int64 = 77\n  end\n";
    let left = |s: &str| format!("f[X](self: {s}, bs: List[Bag], x: X) -> Int64 requires Rank[X]");
    let written = |s: &str| format!("f[A, B](self: {s}, bs: List[Bag[A]], x: B) -> Int64 requires Rank[B]");
    for (spec, member) in [(left("C"), written("P")), (written("C"), left("P")), (left("C"), left("P"))] {
        answers(
            &format!(
                "{rank}  sort S[C]\n    operation {spec}\n  end\n  sort P\n    entity p(n: Int64)\n    provides S[P]\n    \
                 operation {member} = Rank.rank(x)\n  end\n  operation go() -> Int64 = S.f(p(1), [bag([true])], 5)"
            ),
            77,
        );
    }
}

/// A PROVIDER'S OWN LINE GIVES THE ARGUMENT OF A SPEC: `Car provides Sp[Int64]`, so a `List[Car]` is
/// taken by `xs: List[Sp]`, and by `List[Sp[X]]` at `X = Int64`, which another argument is then held
/// to; a `Box[E]` that provides `Sp[List[E]]` gives `List[Int64]`. A list literal of two providers is
/// refused (§4.6, the user, 2026-12-30), unless the call writes the argument. Before the stage the
/// written `[X]` was refused at each call without a bracket, and `count` took the mixed literal.
#[test]
fn a_providers_line_gives_the_argument_of_its_spec() {
    let decls = "  sort Sp[T]\n    operation size(s: Sp) -> Int64\n  end\n  \
                   sort Car\n    entity car(n: Int64)\n    provides Sp[Int64]\n    operation size(c: Car) -> Int64 = 40\n  end\n  \
                   sort Van\n    entity van(n: Int64)\n    provides Sp[Int64]\n    operation size(c: Van) -> Int64 = 2\n  end\n  \
                   sort Bike\n    entity bike(n: Int64)\n    provides Sp[Bool]\n    operation size(c: Bike) -> Int64 = 5\n  end\n  \
                   sort Box[E]\n    entity box(e: E)\n    provides Sp[List[E]]\n    operation size(c: Self) -> Int64 = 1\n  end\n  \
                   operation count(xs: List[Sp]) -> Int64 = List.length(xs)\n  \
                   operation countX[X](xs: List[Sp[X]]) -> Int64 = List.length(xs)\n  \
                   operation two[X](a: List[Sp[X]], b: List[Sp[X]]) -> Int64 = 2\n  \
                   operation same[X](a: Sp[X], b: X) -> X = b\n  \
                   operation ofCars(cs: List[Car]) -> Int64 = Int64.add(count(cs), countX(cs))\n  \
                   operation row(ss: List[Stream[Int64]]) -> Int64 = List.length(ss)\n  \
                   operation ofLists(ls: List[List[Int64]]) -> Int64 = row(ls)\n  operation go() -> Int64 = ";
    for (call, want) in [
        ("count([car(1)])", 1),
        ("ofCars([car(1), car(2)])", 4),
        ("two([car(1)], [van(2)])", 2),
        ("same(car(1), 7)", 7),
        ("List.length(same(box(3), [4, 5]))", 2),
        ("countX[Int64]([car(1), van(2)])", 2),
        ("ofLists([[1], [2]])", 2),
    ] {
        answers(&format!("{decls}{call}"), want);
    }
    for (call, token) in [
        ("count([car(1), van(2)])", "list.element 2 (collection-element-join): expected Car, got Van"),
        ("count([car(1), bike(2)])", "list.element 2 (collection-element-join): expected Car, got Bike"),
        ("two([car(1)], [bike(2)])", "two.b (op-arg): expected List[T = Sp[T = Int64]], got List[T = Bike]"),
        ("List.length(same(box(3), [true]))", "same.b (op-arg): expected List[T = Int64], got List[T = Bool]"),
    ] {
        refused(&format!("{decls}{call}"), &[token]);
    }
}

/// ONLY WHERE NO VALUE STANDS. `mk()` builds a `Bag` of a type that nothing says, and `cell(1)` has no
/// value of its `T`, which is no list of nothing: each stays refused, before the rule too, by design.
#[test]
fn a_type_parameter_that_a_value_meets_is_still_asked_for() {
    for (body, token) in [
        (
            "  operation mk[T]() -> Bag[T] = bag([])\n  operation two[T](bs: List[Bag[T]], b: Bag[T]) -> Int64 = 1\n  \
               operation go() -> Int64 = two([], mk())",
            "mk.type_arg",
        ),
        (
            "  sort Cell[T]\n    entity cell(v: Int64)\n  end\n  operation cl[T](c: Cell[T]) -> Int64 = 1\n  operation go() -> Int64 = cl(cell(1))",
            "cl.type_arg",
        ),
    ] {
        refused(body, &[token]);
    }
}

/// A REQUIREMENT ON SUCH A PARAMETER IS ASKED AT `Nothing`, which every provider answers (§8.7): the
/// call loads where one sort provides the spec, and is refused where none or two do, as the call
/// that writes `Nothing` is.
#[test]
fn a_requirement_at_a_parameter_that_only_an_empty_value_meets_is_asked_at_nothing() {
    let decls = "  import anthill.prelude.{Nothing}\n  sort Rank[T]\n    operation rank(x: T) -> Int64\n  end\n  \
                   operation need[T](bs: List[Bag[T]]) -> Int64 requires Rank[T] = 1\n";
    let by = |n: i64, t: &str| {
        format!("  sort R{n}\n    provides Rank[{t}]\n    operation rank(x: {t}) -> Int64 = {n}\n  end\n")
    };
    for call in ["need([])", "need(nil)", "need[Nothing]([])"] {
        let go = format!("  operation go() -> Int64 = {call}");
        answers(&format!("{decls}{}{go}", by(1, "Int64")), 1);
        refused(&format!("{decls}{go}"), &["need.requires", "no impl provides c0gk0.par.Rank"]);
        refused(&format!("{decls}{}{}{go}", by(1, "Int64"), by(2, "Bool")), &["need.requires", "ambiguous among providers"]);
    }
}

/// A MESSAGE SHOWS THE TYPE AS WRITTEN: the argument left out has no name.
#[test]
fn a_refusal_shows_the_type_as_it_is_written() {
    refused(
        "  operation bags(bs: List[Bag]) -> Int64 = 1\n  operation go() -> Int64 = bags(3)",
        &["expected List[T = Bag], got Int64"],
    );
}
