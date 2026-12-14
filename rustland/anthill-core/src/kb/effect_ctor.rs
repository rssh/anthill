//! WI-20260930-K5KQ9 — THE classification of `anthill.prelude.EffectExpression`'s
//! constructors: the one place a constructor's NAME becomes the form it is.
//!
//! The row algebra (`stdlib/anthill/prelude/sort.anthill`) has six constructors, and its
//! readers — the typer's row walks, the projection elimination, the type and term
//! printers, the occurrence view, the builders and the lowering — each used to classify
//! them by spelling: a prefix stripped here, a qualified name matched there, a short name
//! (which a program's own `merge` shares) elsewhere, and a `_` arm at the end of most. A
//! constructor added to the sort was then refused by one reader, printed by another as if
//! it were a label, and unknown to a third, each without a word.
//!
//! Now every reader decodes a head here — [`EffectCtor::of_qualified_name`] off a name,
//! [`KnowledgeBase::effect_ctor`] off a symbol, [`KnowledgeBase::effect_ctor_of`] off a
//! view — and MATCHES THE KIND with no `_` arm over it, so a constructor added to
//! the `effect_ctors!` table below is a compile error at each reader. A constructor added to the
//! DECLARATION and not to the table is a LOAD error
//! ([`crate::kb::load::LoadError::EffectExpressionDrift`]): the loader holds the sort's body
//! to [`EffectCtor::ALL`], both ways, where that body loads. So a head this does not
//! classify is no constructor of the sort, and that is what lets a reader read `None` as
//! "not the row algebra".

use crate::intern::Symbol;
use crate::kb::term_view::TermView;
use crate::kb::KnowledgeBase;

/// The qualified name of the sort the constructors are declared in — a macro, so the
/// constructor names below are `concat!`ed onto it at compile time.
macro_rules! effect_expression_sort {
    () => {
        "anthill.prelude.EffectExpression"
    };
}

/// THE TABLE: one row per constructor — its variant, its local name, and its fields in
/// declared order. The enum, [`EffectCtor::ALL`] and every name and field list are read
/// off it, so none of them can drift from another.
macro_rules! effect_ctors {
    ($( $(#[$doc:meta])* $variant:ident = $name:literal ( $($field:literal),* ) ),* $(,)?) => {
        /// A constructor of `anthill.prelude.EffectExpression` — see the module doc.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum EffectCtor {
            $( $(#[$doc])* $variant ),*
        }

        impl EffectCtor {
            /// Every constructor, in the table's order.
            pub const ALL: &'static [EffectCtor] = &[$(EffectCtor::$variant),*];

            /// The constructor's name inside its sort (`merge`).
            pub const fn local_name(self) -> &'static str {
                match self {
                    $(EffectCtor::$variant => $name),*
                }
            }

            /// The constructor's qualified name (`anthill.prelude.EffectExpression.merge`).
            pub const fn qualified_name(self) -> &'static str {
                match self {
                    $(EffectCtor::$variant => concat!(effect_expression_sort!(), ".", $name)),*
                }
            }

            /// The constructor's fields, in declared order — the order a term of it holds
            /// its named arguments in, and the order its occurrence's view lists them.
            pub const fn fields(self) -> &'static [&'static str] {
                match self {
                    $(EffectCtor::$variant => &[$($field),*]),*
                }
            }
        }
    };
}

effect_ctors! {
    /// `empty_row` — `{}`, the closed empty row. Nullary, so it is held as the bare
    /// reference a nullary constructor is.
    EmptyRow = "empty_row" (),
    /// `present(label)` — the effect `label` is in the row.
    Present = "present" ("label"),
    /// `guarded(label, guard)` — `label :- guard`, in the row unless the guard is refuted
    /// at the call (proposal 048).
    Guarded = "guarded" ("label", "guard"),
    /// `absent(label)` — `-label`, a guarantee the row lacks it.
    Absent = "absent" ("label"),
    /// `open(tail)` — the row's tail, a row variable or the row it was bound to.
    Open = "open" ("tail"),
    /// `merge(left, right)` — the union of two rows.
    Merge = "merge" ("left", "right"),
}

impl EffectCtor {
    /// The qualified name of the sort the constructors belong to.
    pub const SORT: &'static str = effect_expression_sort!();

    /// THE classification: the constructor `qualified` names, or `None` for any other
    /// name — another sort's constructor, or a member of this sort that is not a
    /// constructor (its `hash` operation).
    pub fn of_qualified_name(qualified: &str) -> Option<EffectCtor> {
        let local = qualified.strip_prefix(Self::SORT)?.strip_prefix('.')?;
        Self::ALL.iter().copied().find(|c| c.local_name() == local)
    }
}

impl KnowledgeBase {
    /// The constructor `sym` is, or `None`.
    ///
    /// A TYPE FACE CLASSIFIES AS ITS CONSTRUCTOR, as every reader read one when each matched
    /// the name: a row rebuilt through a type-context builder comes back with its head on
    /// the face ([`KnowledgeBase::type_context_face`] — `make_sort_ref` and the type-context
    /// lowerings put it on any declaration with a data reading, a row's constructors among
    /// them). MEASURED: refusing a face here fails three `wi_n2yek` rows, whose `merge` row
    /// is then read as an undeclared effect. That a row's atom reaches a reader on its face
    /// at all is the producer's defect — a row atom is no type — and not this one's to
    /// paper over or to change: `typing::type_ctor::reduce_type_ctor` rebuilds a row bound
    /// in a bracket (`Box[EB = {Error[String]}]`) through `make_sort_ref`, which re-heads
    /// its `merge` and `present` on their faces (measured; WI-20261214-GHR23, which takes
    /// this paragraph away).
    pub fn effect_ctor(&self, sym: Symbol) -> Option<EffectCtor> {
        EffectCtor::of_qualified_name(self.qualified_name_of(sym))
    }

    /// The constructor at the head of `v`, on whatever carrier it rides — a nullary one
    /// (`empty_row`) read off its bare reference as well as off an application.
    pub fn effect_ctor_of<V: TermView>(&self, v: &V) -> Option<EffectCtor> {
        self.effect_ctor(v.head(self).functor_sym()?)
    }

    /// The symbol of `ctor`, or `None` on a KB whose prelude was never registered.
    pub fn try_effect_ctor_sym(&self, ctor: EffectCtor) -> Option<Symbol> {
        self.try_resolve_symbol(ctor.qualified_name())
    }

    /// The symbol of `ctor`. Panics on a KB whose prelude was never registered, as every
    /// type builder does.
    pub fn effect_ctor_sym(&self, ctor: EffectCtor) -> Symbol {
        self.resolve_symbol(ctor.qualified_name())
    }
}

#[cfg(test)]
mod tests {
    use super::EffectCtor;

    /// The name a constructor is printed under decodes back to it, and nothing else of
    /// the sort's does.
    #[test]
    fn a_qualified_name_decodes_to_its_constructor_and_no_other() {
        for &c in EffectCtor::ALL {
            assert_eq!(EffectCtor::of_qualified_name(c.qualified_name()), Some(c));
            assert!(c.qualified_name().starts_with(EffectCtor::SORT));
        }
        for other in [
            "anthill.prelude.EffectExpression.hash",
            "anthill.prelude.EffectExpression",
            "anthill.prelude.EffectExpressionX.merge",
            "anthill.prelude.SortedSet.merge",
            "merge",
        ] {
            assert_eq!(EffectCtor::of_qualified_name(other), None, "{other}");
        }
    }
}
