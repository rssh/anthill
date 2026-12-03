//! WI-20261127-V69PS S2a (proposal 077 §1–§2) — A PROVISION'S `where` BLOCK HOLDS RULES. A
//! provision is an anonymous sort, and a rule written in its block is a rule of that sort: the
//! parser keeps it on the clause (`ProvidesClause.rules`), never flattened into the carrier as
//! the block's operations are (066), so it is no rule of the carrier's own. Which relation its
//! head names is the loader's question, and it is the block's own (077 §2, decided 2026-12-03);
//! until S2b loads it, a block's rule is refused at load by name — a dropped clause would read
//! as a provision that answers nothing.
//!
//! BACK-OUT, measured at each site (2026-12-03): the grammar's `_provides_member` back to
//! operations only — the parity case below parses with 5 error nodes, 0 restored, so
//! [`a_where_blocks_rules_stay_on_its_clause`] meets a parse error; the converter's
//! `rule_declaration` arm removed — both rows fail, the second on the converter's "unexpected
//! node in a provision's `where` block" in place of the refusal; the loader's refusal removed —
//! [`a_where_blocks_rule_is_refused_until_s2b`] fails (the load is clean, the clause gone), the
//! first passes. The parser-parity case
//! `testdata/parser-parity/wi777/accept/provision_rule_members.anthill` holds both parsers to
//! it.

use anthill_core::intern::SymbolTable;
use anthill_core::parse::{
    self,
    ir::{Item, SortWithBody},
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
  import anthill.reflect.{SortDomain}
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

/// The block's two rules stay on its clause, in both body forms, and the carrier gets no rule
/// of its own from them.
#[test]
fn a_where_blocks_rules_stay_on_its_clause() {
    for (open, close) in [("where", "end"), ("where {", "}")] {
        let src = COLOUR.replace("OPEN", open).replace("CLOSE", close);
        let parsed = parse::parse(&src).unwrap_or_else(|e| panic!("`{open} … {close}` should parse: {e:?}"));
        let sort = find_sort(&parsed.items, &parsed.symbols, "Colour").expect("the sort Colour");
        let clause = sort
            .items
            .iter()
            .find_map(|i| match i {
                Item::ProvidesClause(pc) => Some(pc),
                _ => None,
            })
            .expect("the provision clause");
        assert_eq!(clause.rules.len(), 2, "`{open} … {close}`: the block's two rules");
        assert!(
            !sort.items.iter().any(|i| matches!(i, Item::Rule(_))),
            "`{open} … {close}`: no rule of the carrier's own"
        );
    }
}

/// A block's rule is refused at load, by name, until S2b loads it as the block's own.
#[test]
fn a_where_blocks_rule_is_refused_until_s2b() {
    let src = COLOUR.replace("OPEN", "where").replace("CLOSE", "end");
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&src),
        &["a rule in a provision's `where` block", "is not loaded yet", "proposal 077"],
        "the block's rule",
    );
}
