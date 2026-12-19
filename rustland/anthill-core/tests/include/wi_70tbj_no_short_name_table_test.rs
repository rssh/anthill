//! WI-20261216-70TBJ — NO SHORT-NAME TABLE (operation-call-model.md §5.4). A provider's own
//! member is read from its scope, a spec's operation named by a short name from the spec's, and
//! a provider inherits nothing by name: where it writes no implementation, the spec's default
//! answers, and never an operation of another spec it provides.
//!
//! What it replaced: `SortOpsTable.by_impl`, `provider → short name → operation`, whose second
//! pass copied every operation of a provided spec onto the provider, one row per short name. A
//! dispatch with no supplier fell back to that row, so a provider of two specs that both declare
//! `find` answered one spec's `find` for the other's by the order the provisions were written in
//! (WI-20260825-EBMG8), and a `where`-block member was copied onto every provider of the sort that
//! writes the block (WI-20261020-85BMG (b)).
//!
//! The census (every reader of the table run beside its replacement over the anthill-core suite,
//! every disagreement recorded) and each moved answer are in the ticket. The rows here are the
//! moved answers a program observes; with the table's fallback put back (the walk answering the
//! row pass 2 wrote, and `op_backed` reading it) the first two fail as their docs say
//! (MEASURED). The last two are what /code-review found the first cut moved that it should not
//! have: the table's `NoMatch` for a provider with no row, kept for a body-less operation at a
//! provider with no provision of its spec, and the equality index reading the members the walk
//! reads. The opaque provider whose own member only its scope holds is
//! `wi_v69ps_s3b_type_value_made_from_the_type_test::an_opaque_provider_implements_an_operation_directly_or_not_at_all`;
//! the equality index's answer is
//! `kb::wi_70tbj_equality_index_tests::every_carriers_eq_is_a_carrier_eq_member`.

use crate::common::{assert_refused_naming, load_errors_of, run_int64};

/// `S1` and `S2` both declare `find`, `S1` with a body; `C` provides both and writes no `find`.
fn two_finds(s1_first: bool, own: &str) -> String {
    let (a, b) = if s1_first {
        ("    provides S1[T = C]\n", "    provides S2[T = C]\n")
    } else {
        ("    provides S2[T = C]\n", "    provides S1[T = C]\n")
    };
    format!(
        "namespace wi70tbj.find\n  import anthill.prelude.Int64\n  \
         sort S1\n    sort T = ?\n    operation find(x: T) -> Int64 = 1\n  end\n  \
         sort S2\n    sort T = ?\n    operation find(x: T) -> Int64\n  end\n  \
         sort C\n    entity c\n{a}{b}{own}  end\n  \
         operation viaS1[Q](x: Q) -> Int64 requires S1[T = Q] = S1.find[T = Q](x)\n  \
         operation viaS2[Q](x: Q) -> Int64 requires S2[T = Q] = S2.find[T = Q](x)\n  \
         operation run1() -> Int64 = viaS1[Q = C](c())\n  \
         operation run2() -> Int64 = viaS2[Q = C](c())\nend\n"
    )
}

/// A PROVIDER INHERITS NOTHING BY NAME: `S1.find` is no implementation of `S2.find`, whatever
/// the two are called, so `C` backs no `S2.find` and its provision of `S2` is refused at load,
/// in either order of the two `provides`. FAILS with the table's fallback put back: written
/// `S1` first, the program loaded and `viaS2` answered `S1.find`'s 1; written `S2` first, it was
/// refused — the order of two lines chose (MEASURED). The control: `C`'s own `find` is the
/// implementation of both, 5 through either spec, in either order.
#[test]
fn a_provider_inherits_no_operation_of_another_spec_by_name() {
    for s1_first in [true, false] {
        assert_refused_naming(
            &load_errors_of(&two_finds(s1_first, "")),
            &[
                "'wi70tbj.find.C' provides 'wi70tbj.find.S2' but backs no operation 'wi70tbj.find.S2.find'",
            ],
            &format!("`S1` written first: {s1_first}"),
        );
        let own = two_finds(s1_first, "    operation find(x: C) -> Int64 = 5\n");
        assert_eq!(run_int64(&own, "wi70tbj.find.run1"), Ok(5), "`S1` first: {s1_first}");
        assert_eq!(run_int64(&own, "wi70tbj.find.run2"), Ok(5), "`S1` first: {s1_first}");
    }
}

/// `Named` writes `show` in the `where` block of its provision of `Shows`; `Dog` provides
/// `Named`, and `Gate2`, which forwards to `Gate`, whose body-less `show` takes two arguments.
fn gate(dog_show: &str) -> String {
    format!(
        r#"
namespace wi70tbj.gate
  import anthill.prelude.{{String, Int64}}
  sort Shows
    sort T = ?
    operation show(x: T) -> String
  end
  sort Named
    sort T = ?
    operation name(x: T) -> String
    provides Shows[T = T] where
      operation show(x: T) -> String = Named.name(x)
    end
  end
  sort Gate
    sort T = ?
    operation show(g: T, n: Int64) -> Int64
  end
  sort Gate2
    sort T = ?
    provides Gate[T = T]
  end
  sort Dog
    entity dog
    provides Named[T = Dog] where
      operation name(x: Dog) -> String = "dog"
    end
    provides Gate2[T = Dog]
{dog_show}  end
  operation run() -> Int64 = Gate.show(dog(), 1)
end
"#
    )
}

/// A `where`-BLOCK MEMBER IS NO OPERATION OF THE BLOCK SORT'S PROVIDERS (WI-20261020-85BMG (b)):
/// `Named.show` backs `Named`'s provision of `Shows` and nothing else, so `Dog`, which reaches
/// `Gate` through `Gate2`, backs no `Gate.show`, and the provision and the call are refused at
/// load. FAILS with the table's fallback put back: the table copied `Named.show` onto `Dog`
/// under `show`, the program loaded, and `Gate.show(dog(), 1)` died "expected 1 args, got 2"
/// (MEASURED; 85BMG's own measurement of 2026-11-06). The control: `Dog`'s own two-argument
/// `show` answers the call, 42.
#[test]
fn a_where_block_member_is_no_operation_of_its_sorts_providers() {
    assert_refused_naming(
        &load_errors_of(&gate("")),
        &[
            "'wi70tbj.gate.Dog' provides 'wi70tbj.gate.Gate' but backs no operation 'wi70tbj.gate.Gate.show'",
            "`wi70tbj.gate.Dog` provides `wi70tbj.gate.Gate` but supplies no `show`",
        ],
        "`Dog` writing no `show`",
    );
    let own = gate("    operation show(g: Dog, n: Int64) -> Int64 = n + 41\n");
    assert_eq!(run_int64(&own, "wi70tbj.gate.run"), Ok(42));
}

/// `One` reaches `Iter` only through `Strm`'s instance for its carriers (`Strm provides
/// Iter[C = Self, …]`, proposal 073 §2), and `Iter.first` has no body; nothing supplies it at
/// `One`.
const ABSTRACT: &str = r#"
namespace wi70tbj.abs
  import anthill.prelude.{Int64}
  sort Strm
    sort T = ?
    operation head(s: Self) -> s.T
    provides Iter[C = Self, Element = T]
    operation iterator(s: Self) -> Strm[T = s.T] = s
  end
  sort Iter
    sort C = ?
    sort Element = ?
    operation iterator(c: C) -> Strm[T = c.Element]
    operation first(c: C) -> Element
  end
  sort One
    sort T = ?
    entity one(v: T)
    provides Strm[T = T]
    operation head(o: Self) -> T = o.v
  end
  rule viaRule(?r) :- Iter.first(one(v: 7), ?r)
end
"#;

/// A PROVIDER WITH NO PROVISION OF THE SPEC, AT WHICH NOTHING SUPPLIES A BODY-LESS OPERATION, IS
/// NO MATCH for its dispatch: the walk answers the operation itself, which runs nothing, and no
/// provision check owed `One` an implementation. The goal in a rule body is refused at load.
/// FAILS with that check backed out of `resolve_at_goal` (found by /code-review): the program
/// loaded clean and the goal answered nothing (MEASURED). It was the short-name table's `NoMatch`
/// for a provider with no row of the name; the call in an operation body is refused either
/// way, by `CarrierSuppliesNoMember` without it.
#[test]
fn a_provider_without_a_provision_of_the_spec_supplies_no_body_less_operation() {
    assert_refused_naming(
        &load_errors_of(ABSTRACT),
        &["wi70tbj.abs.Iter.first.dispatch", "no impl matches"],
        "`Iter.first(one(v: 7), ?r)` in a rule body",
    );
}

/// AN OPAQUE SORT'S OWN `neq` IS REFUSED (WI-1125), as any carrier's is: `Handle` has no
/// `SortInfo` record, and its members, written in its `namespace Handle` entry, are in its scope,
/// where the supplier walk reads a provider's own member — so the equality index reads the
/// providers of `PartialEq` as well as the sorts the records list. FAILS with the index's carrier
/// domain read off the records alone (found by /code-review): the program loaded clean, the walk
/// answering `Handle.neq` for `PartialEq.neq`, which every evaluator computes as `not(eq)`
/// (MEASURED).
#[test]
fn an_opaque_sorts_own_neq_is_refused() {
    let src = r#"
namespace wi70tbj.opq
  import anthill.prelude.{Bool, PartialEq}
  sort Handle = ?
  namespace Handle
    provides PartialEq[T = Handle]
    operation neq(a: Handle, b: Handle) -> Bool = false
  end
end
"#;
    assert_refused_naming(
        &load_errors_of(src),
        &["`neq` is not an override point", "carrier 'wi70tbj.opq.Handle' supplies its own `neq`"],
        "an opaque sort's own `neq`",
    );
}
