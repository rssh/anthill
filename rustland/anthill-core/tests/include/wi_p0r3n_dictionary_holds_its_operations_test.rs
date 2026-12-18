//! WI-20261216-P0R3N — a dictionary holds the implementation of each operation of its spec,
//! chosen where the dictionary is built, and every dispatch through it reads that entry
//! (`docs/design/operation-call-model.md` §2.1, §5.2). Nothing selects an implementation at
//! run time (§3).
//!
//! ## Back-out
//!
//! MEASURED 2026-12-18, each alone, by a temporary edit:
//!   * eval's dispatch asking the supplier walk again (`Interpreter::dispatch_via_sort_ops_table`
//!     calling `typing::resolve_op_target_at` before it reads the dictionary) —
//!     `a_dispatch_through_a_dictionary_resolves_nothing` fails, the counter at 160 over the run
//!     (a walk per dispatch, the default's two included);
//!   * `Dictionary.ops` listing the provider's short-name table, as it did —
//!     `a_dictionary_of_one_spec_lists_that_specs_operations` fails: `WT.tagBar`, `WT.eq`,
//!     `WT.hash`, `TypeValue.type_value`, … beside `Tag`'s.
//!
//! The counter's PREMISE (it counts the walk at all) is asserted where the program loads.

use anthill_core::eval::{HostValue, Interpreter, Value};

use crate::common::interp_for;

const DICT: &str = "anthill.realization.runtime.Dictionary";

fn int(interp: &mut Interpreter, entry: &str) -> i64 {
    match interp.call(entry, &HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Int(n)) => n,
        other => panic!("`{entry}` answered no Int64: {other:?}"),
    }
}

/// The entries `Dictionary.ops(d)` lists, `(op, implementation)` by qualified name.
fn ops_of(interp: &mut Interpreter, d: Value) -> Vec<(String, String)> {
    let list = interp
        .call(&format!("{DICT}.ops"), &HostValue::all(&[d]))
        .map(|h| h.value)
        .expect("`Dictionary.ops` answers");
    let entry = |interp: &Interpreter, row: &Value, key: &str| match row {
        Value::Tuple { named, .. } => named
            .iter()
            .find(|(k, _)| interp.kb().local_name_of(*k) == key)
            .and_then(|(_, v)| interp.kb().value_symbol(v))
            .map(|s| interp.kb().qualified_name_of(s).to_string())
            .unwrap_or_else(|| panic!("an entry holds `{key}`: {row:?}")),
        other => panic!("an entry is an `(op, implementation)` tuple, got {other:?}"),
    };
    crate::common::list_heads(&list)
        .iter()
        .map(|row| (entry(interp, row, "op"), entry(interp, row, "implementation")))
        .collect()
}

/// `Desc` with a body-less `name` and a defaulted `twice`; `Leaf` writes `name`, `Bound` binds it.
/// `run(n)` dispatches through a `requires` `3 * n` times.
const DISPATCH: &str = r#"
namespace p0r3n.dispatch
  import anthill.prelude.{Int64, Bool}
  sort Desc
    sort T = ?
    operation name(x: T) -> Int64
    operation twice(x: T) -> Int64 = name(x) + name(x)
  end
  sort Leaf
    import anthill.prelude.{Int64}
    entity leaf(v: Int64)
    provides Desc[T = Leaf]
    operation name(x: Leaf) -> Int64 = match x case leaf(v) -> v
  end
  sort Bound
    import anthill.prelude.{Int64}
    entity bound
    provides Desc[T = Bound, name = Bound.seven]
    operation seven(x: Bound) -> Int64 = 7
  end
  operation viaName[A](a: A) -> Int64 requires Desc[T = A] = Desc.name(a)
  operation viaTwice[A](a: A) -> Int64 requires Desc[T = A] = Desc.twice(a)
  operation run(n: Int64) -> Int64 =
    if Int64.gt(n, 0) then viaName(leaf(v: 1)) + viaTwice(bound) + run(n - 1) else 0
  operation few() -> Int64 = run(1)
  operation many() -> Int64 = run(40)
end
"#;

/// Every dispatch through a dictionary reads the implementation it holds: a run of 120 of them —
/// a provider's own member, a provision's binding, a default whose body dispatches again —
/// walks the suppliers not once. The walk ran where the dictionaries were built, at load.
#[test]
fn a_dispatch_through_a_dictionary_resolves_nothing() {
    let walks_at_load = anthill_core::kb::typing::supplier_walks_by_this_thread();
    let mut interp = interp_for(DISPATCH);
    assert!(
        anthill_core::kb::typing::supplier_walks_by_this_thread() > walks_at_load,
        "PREMISE: the counter counts the walk, which the load runs where it builds dictionaries"
    );
    // The first call of an entry may type the host's call (`Interpreter::call`); what is
    // measured is the run.
    assert_eq!(int(&mut interp, "p0r3n.dispatch.few"), 1 + 14);
    let _ = int(&mut interp, "p0r3n.dispatch.many");
    let before = anthill_core::kb::typing::supplier_walks_by_this_thread();
    assert_eq!(int(&mut interp, "p0r3n.dispatch.many"), 40 * (1 + 14));
    assert_eq!(
        anthill_core::kb::typing::supplier_walks_by_this_thread() - before,
        0,
        "120 dispatches through dictionaries chose no implementation at run time"
    );
}

/// `Dictionary.ops` of `WT`'s `Tag[T = Foo]` dictionary lists `Tag`'s operations, each with the
/// implementation the dictionary holds at `Foo` — `tag` is `WT.tagFoo`, `base` the default — and
/// not `Other`'s, which `WT` provides too: the value says which spec it is a dictionary of.
#[test]
fn a_dictionary_of_one_spec_lists_that_specs_operations() {
    let src = r#"
namespace p0r3n.tag
  import anthill.prelude.Int64
  import anthill.realization.runtime.Dictionary
  sort Tag
    sort T = ?
    operation tag(x: T) -> Int64
    operation base(x: T) -> Int64 = 100
  end
  sort Other
    sort T = ?
    operation other(x: T) -> Int64
  end
  sort Foo
    entity foo
  end
  sort Bar
    entity bar
  end
  sort WT
    entity wt
    provides Tag[T = Foo, tag = WT.tagFoo]
    provides Tag[T = Bar, tag = WT.tagBar]
    provides Other[T = WT]
    operation tagFoo(x: Foo) -> Int64 = 1
    operation tagBar(x: Bar) -> Int64 = 2
    operation other(x: WT) -> Int64 = 3
  end
  operation dFoo() -> Tag[T = Foo] = Dictionary.instance[Tag[T = Foo], Tag = WT]()
end
"#;
    let mut interp = interp_for(src);
    let d = interp.call("p0r3n.tag.dFoo", &HostValue::all(&[])).map(|h| h.value).expect("dFoo");
    let d = interp.carried(d);
    assert_eq!(
        ops_of(&mut interp, d),
        [
            ("p0r3n.tag.Tag.tag".to_string(), "p0r3n.tag.WT.tagFoo".to_string()),
            ("p0r3n.tag.Tag.base".to_string(), "p0r3n.tag.Tag.base".to_string()),
        ]
    );
}
