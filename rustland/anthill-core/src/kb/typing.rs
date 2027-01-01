//! Typing pass — type-check expressions following typing_pass_spec.anthill.
//!
//! Rust implementation of TypingEnv, TypeResult, TypeError, and type_check.
//! Types carry logical variables and unify; a type rides as a `TermId` or as a `Value`
//! carrier (`Value::Node` for arrows and other binders) — see the representation note in
//! the top-level CLAUDE.md. Effects are tracked as a list of effect values alongside the
//! value type.
//!
//! LAYOUT. The typer is one module split across files for navigation, NOT encapsulation:
//! every child starts with `use super::*;` and is glob-imported back here, so the files
//! share one namespace and a `pub(super)` item is visible to the whole typer. There is no
//! encapsulation seam to cut along — WI-20260830-009H2 measured the call graph (one
//! community holds 903 of its 1001 free functions). Where things live:
//!
//!  * Diagnostics — `error` (`TypeError`), `display` (type rendering).
//!  * State — `env` (`TypingEnv`, `FlowEnv`, `Env`), `gamma` (proving from Γ),
//!    `result` (`TypeResult`), `type_ctor` (type-level constructors, relation schemas).
//!  * The expression walker — `expr` (entry points, work ops), `visit` / `build` (the two
//!    halves of the iterative typer), `forms`, `apply` (`check_apply_iter`), `arg_hints`,
//!    `args`, `param_defaults` (a call's defaulted arguments), `constructor`, `callable`, `relation`, `eta`, `dot_rule`, `type_receiver`
//!    (a dot on a receiver that denotes a sort), `pattern`, `projection`.
//!  * Dispatch and dictionaries — `call_class`, `dispatch`, `slots`, `dict`,
//!    `dep_projection`, `bridge`, `requires`, `selection_dictionary` (a host's question,
//!    before any call, of what a call selecting a provider would be handed).
//!  * Instance synthesis and provisions — `synth`, `candidates`, `provides_index`,
//!    `provision`, `carrier`, `coherence`.
//!  * Type relations — `unify`, `subtype`, `type_pattern` (what a type pattern admits),
//!    `effects`, `guarded_row` (a body held to the guarded elements of its own row),
//!    `tuples` (under `tuple_align`), `sort_alias`, `type_preds`, `extract`, `value_type`.
//!  * Declaration checks — `sorts` (`type_check_sorts`), `signature`, `contract_renaming`
//!    (an override's contract clauses up to a renaming of their variables), `elaborate`,
//!    `op_bodies`.
//!  * Rules — `rules`, `rule_requirements`, `call_shape`, `rule_dispatch`, `rule_constraints`,
//!    `goal_column_types` (the types a goal puts its relation's columns at, which its routing reads),
//!    `unproved_values` (a value with no proof, at a type that has no test).
use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::rc::Rc;

use smallvec::SmallVec;

use super::discrim::SubstTree;
use super::effect_ctor::EffectCtor;
use super::load::LoadError;
use super::node_occurrence::{
    for_each_child, for_each_pattern_binder, for_each_pattern_child, materialize_from_handle,
    pattern_annotation_value, value_to_pattern_annotation, value_to_term, with_pattern_annotation,
    EffectExprNode, Expr, MatchBranch, NodeKind, NodeOccurrence, Pattern, TypeChild, TypeNode,
};
use super::persist_subst::BindValue;
use super::resolve::PositionalPlan;
use super::subst::Substitution;
use super::term::{Literal, Term, TermId, Var, VarId};
use super::term_view::{
    views_equal_matching_vars, views_structurally_equal, TermIdView, TermView, ViewHead, ViewItem,
};
use super::{KnowledgeBase, MintedParam, ProvisionCondition, RuleId, SortKind};
use crate::eval::dictionary::DictionaryOps;
use crate::eval::value::{Dictionary, Value};
use crate::intern::{is_positional_label_at, positional_label, ScopeId, Symbol};
use crate::parse::desugar_target as dt;
use crate::span::Span;

/// The typer's own unit tests, moved out of `typing.rs` by WI-20260830-009H2. See
/// `typing/tests.rs` for what that move did and, just as importantly, what it did NOT do.
#[cfg(test)]
mod tests;

/// WI-799: the alignment policy and its axes, SEALED in a private module.
/// WI-803 added a THIRD axis ([`TupleOrder`]); the seal below is stated over the
/// width×names pair because that is the pairing it has to make unconstructible.
///
/// Width and names are independent, which yields FOUR combinations while only
/// THREE are disciplines. The fourth — `Subset` width with the synthetic escape —
/// is not
/// merely unused, it is UNSOUND: the escape branch in
/// [`align_named_tuple_slots`] zips the two lists without consulting width, and
/// `zip` stops at the shorter one, so a subset width would silently relate
/// `(a: Int64, b: String, c: Bool)` to the positional `(Int64, String)` by
/// truncation — precisely the relation proposal 004 rule 4 forbids, reached
/// through the back door of the OTHER axis.
///
/// So the fields are private to this module and the three constants are the only
/// constructors: the illegal combination is a COMPILE ERROR outside, not a
/// convention. This is why the constants are associated rather than free consts
/// in the [`GateSpec`](crate::kb::resolve) style — here they are the type's
/// constructors, not merely named values of it.
mod tuple_align;
use tuple_align::{TupleAlign, TupleNames, TupleOrder, TupleWidth};

mod call_shape;
mod apply;
mod arg_hints;
mod args;
mod block_members;
mod bridge;
mod build;
mod call_class;
mod callable;
mod candidates;
mod carrier;
mod checked_provisions;
mod coherence;
mod constructor;
mod contract_renaming;
mod dep_projection;
mod dict;
mod dispatch;
mod display;
mod dot_rule;
mod effects;
mod fact_goals;
mod goal_column_types;
mod elaborate;
mod env;
mod error;
mod eta;
mod expr;
mod extract;
mod forms;
mod instances;
mod gamma;
mod guarded_row;
mod join_instantiation;
mod kinds;
mod memory;
mod op_bodies;
mod param_defaults;
mod pattern;
mod projection;
mod provider_constraint;
mod provides_index;
mod provision;
mod relation;
mod requires;
mod result;
mod rule_choice;
mod rule_constraints;
mod rule_dispatch;
mod rule_goal_routes;
mod rule_requirements;
mod rules;
mod sealed;
mod selection_dictionary;
mod signature;
mod slots;
mod sort_alias;
mod sort_carrier;
mod sort_goals;
mod sorts;
mod subtype;
mod synth;
mod tuples;
mod caller_fills;
mod type_ctor;
mod unproved_values;
mod written_values;
mod type_requirements;
mod type_pattern;
mod type_receiver;
mod type_preds;
mod unify;
mod value_type;
mod visit;

use call_shape::*;
pub use apply::*;
use arg_hints::*;
pub(crate) use args::*;
pub(crate) use block_members::*;
pub(crate) use bridge::*;
pub(crate) use build::*;
pub use call_class::*;
pub(crate) use callable::*;
pub use candidates::*;
pub use carrier::*;
pub use checked_provisions::*;
pub use coherence::*;
use constructor::*;
pub(crate) use constructor::set_construction_of;
use contract_renaming::*;
pub use dep_projection::*;
pub use dict::*;
pub use dispatch::*;
pub use display::*;
use dot_rule::*;
pub(crate) use effects::*;
pub(crate) use fact_goals::*;
use goal_column_types::*;
use elaborate::*;
pub(crate) use elaborate::{type_value_spec_sym, value_is_anonymous_wildcard};
pub use env::*;
pub use instances::*;
pub use error::*;
pub(crate) use eta::*;
pub use expr::*;
pub use extract::*;
pub(crate) use forms::*;
pub use gamma::*;
pub(crate) use guarded_row::*;
use join_instantiation::*;
pub(crate) use kinds::*;
pub(crate) use memory::*;
use op_bodies::*;
pub(crate) use op_bodies::{body_is_typed, body_readiness, BodiesInRun, BodyReadiness};
pub(crate) use param_defaults::*;
use pattern::*;
pub(crate) use projection::*;
pub(crate) use provider_constraint::*;
pub(crate) use provides_index::*;
pub use provides_index::{
    forwarding_rounds_by_this_thread, provider_index_agreement_reads_by_this_thread,
};
pub use provision::positions_typed_at_a_spec_over_a_parameter;
pub(crate) use provision::*;
pub(crate) use relation::*;
pub use requires::*;
pub use result::*;
use rule_choice::*;
pub(crate) use rule_choice::{goal_type_keys, written_column_types};
use rule_constraints::*;
pub(crate) use rule_constraints::is_structural_type_form;
use rule_dispatch::*;
use rule_goal_routes::*;
use caller_fills::*;
pub(crate) use caller_fills::{body_without_added_goals, variables_of_goal};
pub use caller_fills::is_added_to_a_query;
use unproved_values::*;
use written_values::*;
pub(crate) use written_values::{holds_at_type, WrittenValue};
use type_requirements::*;
pub(crate) use rule_goal_routes::body_without_goal_markers;
pub(crate) use rule_goal_routes::instance_dictionary_at_read_type;
pub(crate) use rule_goal_routes::route_query_goals;
pub(crate) use rule_goal_routes::type_params_as_vars;
pub(crate) use rule_requirements::*;
pub use rules::{fill_goal_type, FillGoalType, is_typed_head_domain_goal};
pub use rule_requirements::is_inferred_requirement_read;
pub(crate) use rules::*;
pub use sealed::*;
pub use selection_dictionary::*;
pub use signature::*;
pub use slots::*;
pub(crate) use sort_alias::*;
pub(crate) use sort_carrier::*;
pub(crate) use sort_goals::*;
pub use sorts::*;
pub use subtype::*;
pub use synth::*;
use tuples::*;
use type_ctor::*;
pub(crate) use type_ctor::{
    is_type_ctor_sort, schema_fields, type_mentions_unresolved_name, written_bound_reduced,
};
pub(crate) use type_pattern::*;
use type_receiver::*;
pub(crate) use type_receiver::{
    alias_bound_member, alias_member, bracket_member, declared_type_member, AliasMember,
    BoundMember,
};
pub use type_preds::*;
pub use unify::*;
pub use value_type::*;
use visit::*;
