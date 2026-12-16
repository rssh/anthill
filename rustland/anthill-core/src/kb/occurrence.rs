//! WI-251 — the legacy `OccurrenceStore` arena and `OccurrenceId` /
//! `ExprOccurrenceId` handles were deleted in favor of the value-typed
//! `NodeOccurrence` tree (see `node_occurrence.rs`). Spans are looked
//! up via `kb.term_spans` / `kb.functor_spans` side-tables populated
//! during load. This module now only houses `PassId`, the
//! identifier for synthesizing passes that produce `Synthesized`
//! origins on a NodeOccurrence — kept here for stable import paths.
//!
//! See: docs/design/occurrence-as-value-type.md

use crate::intern::Symbol;

/// Identifier for a compiler pass that can synthesize occurrences.
/// Newtype over Symbol — typed wrapper preventing accidental Symbol
/// mixing; same 4-byte cost. Passes register once at KB construction
/// (or first use) via `kb.register_pass("anthill.kb.passes.<name>")
/// -> PassId`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PassId(Symbol);

impl PassId {
    pub fn symbol(self) -> Symbol {
        self.0
    }

    pub(crate) fn from_symbol(sym: Symbol) -> Self {
        PassId(sym)
    }
}

/// The `PassId` tagging a MACRO-BUILT occurrence — the sibling of
/// [`simp_pass`](crate::kb::simp_rewrite::simp_pass), which tags a template-SUBSTITUTED
/// one. `make_apply`'s doc has named the split since WI-722: it is what distinguishes a
/// node a macro constructed from one the `@[simp]` engine substituted.
///
/// WI-20260820-5R2XT gave that distinction its first READER
/// ([`NodeOccurrence::surface_call_name`](crate::kb::node_occurrence::NodeOccurrence::surface_call_name)),
/// and moved the name here so it has ONE owner: it was spelled out at each of the two
/// splice builtins, and a reader comparing against a third copy would have been a silent
/// no-match rather than a compile error.
pub(crate) const MACRO_EXPAND_PASS_NAME: &str = "anthill.kb.passes.macro_expand";

/// The `PassId` tagging a call the typer built for a set literal — `HashSet.insert(…
/// HashSet.empty[T = X]() …, e)`, its provider's construction (WI-20260926-QCJ0B,
/// `typing::desugar_set_literal`). In a rule body that construction is evaluated whole, as an
/// `if` is, and the rule's evaluation tells it by this pass (`resolve::evaluate::evaluated_form`).
pub(crate) const SET_LITERAL_PASS_NAME: &str = "anthill.kb.passes.set_literal";

/// The operation whose function value `o` is: a reference to it the typer marked as one
/// (`CallClass::EtaOpRef`). An operation body's name is one where it stands at a function type
/// (`typing::member_as_function`), and so is a rule body's or a query's nullary name there
/// (kernel-language §5.4; 077 S3b.6b++, decided with the user 2026-12-16, "Pass the function";
/// `typing::goals_with_function_values`). The loader builds a nullary name as its call, which it
/// is anywhere else; the resolver evaluates this node where it stands, to the function value
/// (`resolve::evaluate::evaluated_form`). `None` for any other node.
pub(crate) fn function_value_operation(o: &crate::kb::node_occurrence::NodeOccurrence) -> Option<Symbol> {
    match o.as_expr()? {
        crate::kb::node_occurrence::Expr::VarRef { name } if o.eta_slot_labels().is_some() => Some(*name),
        _ => None,
    }
}

pub(crate) fn macro_expand_pass(kb: &mut crate::kb::KnowledgeBase) -> PassId {
    kb.register_pass(MACRO_EXPAND_PASS_NAME)
}
