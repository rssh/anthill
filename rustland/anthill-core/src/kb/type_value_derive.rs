//! WI-20260919-HXGXF (proposal 065 §2) — NO `anthill.reflect.TypeValue` IS WRITTEN.
//!
//! `TypeValue[T]` is evidence that the rigid `T` may be read as a value, and `type_value()`
//! answers the `Type` it names. Every type has one, made from the type where a call needs it —
//! a sort's by `typing::synth`'s `sort_type_value_instance`, a tuple's by `tuple_instance`, an
//! effect row's by `row_type_value_instance` — and none is written (065 §2: a forgeable instance
//! turns every type read into a claim instead of a fact). This pass refuses one that is. It
//! stores nothing.
//!
//! **IT STORED A FACT PER SORT** until proposal 077 S3b's step after 6b++ (decided with the user
//! 2026-12-15: "Next step, with search"; "For each type we can generate TypeValue. That's all"):
//! `S provides TypeValue[T = S] :- TypeValue[T = p]…`, whose dictionary carried `S`'s own
//! `requires` before its parameters' evidence, behind a demand gate, skipping every sort a
//! provision names as a spec. MEASURED with one search on: `TypeValue.type_value[T = Cat]()`
//! over `Cat requires Animal` answered `Animal` — the fact of `Cat` failed on its `requires`, and
//! `Animal`'s answered — and a sort `ShapeProvider provides Shape` names had none.
//!
//! **WHY NO OPERATION IS NEEDED.** `TypeValue.type_value` is body-less and backed by a BUILTIN on
//! the spec op (`BuiltinTag::TypeValueOf`, registered in `load`), which reads the dictionary the
//! call is handed (`typing::type_of_type_value_dictionary`). `type_value[X]()` takes no argument,
//! so nothing but that dictionary carries the type. See the spec's own comment in
//! `stdlib/anthill/reflect/reflect.anthill`.

use crate::kb::KnowledgeBase;

/// Refuse every written `TypeValue` provision. Runs before the typer, where every row of the
/// relation is one a program wrote.
///
/// Reads the provision relation rather than the three SYNTAXES that fill it (a carrier's body, a
/// `namespace <Carrier>` block, a witness sort), so a spelling cannot escape by being added
/// elsewhere — the WI-835 lesson about enumerating positions instead of reading the producer. The
/// refusal is about who WROTE the provision, so it names the PROVIDER (WI-20261121-JE2MT): a
/// witness `sort W { provides TypeValue[T = C] }` is `W`'s clause, and `C` wrote nothing.
pub(crate) fn run(kb: &mut KnowledgeBase) -> Vec<super::load::LoadError> {
    let Some(spec) = kb.try_resolve_symbol("anthill.reflect.TypeValue") else {
        return Vec::new();
    };
    let mut providers: Vec<String> = super::typing::providers_of_spec(kb, spec)
        .into_iter()
        .map(|p| kb.qualified_name_of(p).to_string())
        .collect();
    // In name order, once each, so a refusal of several providers reads the same on every run.
    providers.sort();
    providers.dedup();
    providers
        .into_iter()
        .map(|provider| super::load::LoadError::HandWrittenTypeValue { provider })
        .collect()
}
