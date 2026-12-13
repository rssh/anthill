//! WI-20260930-K5KQ9 — the constructors of `anthill.prelude.EffectExpression` have ONE
//! classification, `EffectCtor` (kb/effect_ctor.rs), and every reader of a row matches it
//! exhaustively. A constructor the stdlib declares and that table does not know is no
//! longer refused by one reader, printed as a label by another and unknown to a third: the
//! load refuses it, where the sort's body loads (`LoadError::EffectExpressionDrift`), and
//! the same for a constructor the table has and the declaration dropped.
//!
//! The readers themselves are exercised by every test that types, prints or unifies a
//! row; what is new and observable is the drift refusal, and `guarded`'s registration at
//! bootstrap (the one constructor the bootstrap's own list had left out).
//!
//! ── WHICH TESTS FAIL WHEN THE CHANGE IS BACKED OUT ─────────────────────────────
//!
//! Removing the `check_effect_expression_constructors` call from `enter_sort_with_body`
//! fails `a_constructor_the_engine_does_not_classify_is_refused_at_load` (the patched
//! library loads clean) and `a_constructor_the_declaration_drops_is_refused_at_load`
//! (refused, but not for the drift). Leaving `guarded` out of the bootstrap's registration,
//! as its hand-written list did, fails `the_bootstrap_registers_every_constructor` (the
//! symbol is missing; its builder panics in `resolve_symbol`). MEASURED, both back-outs at
//! once: those three fail and `the_library_as_shipped_matches_the_table` passes, which it
//! does either way BY DESIGN — it is what the two refusals must disagree with.

use anthill_core::kb::effect_ctor::EffectCtor;
use anthill_core::kb::load::{self, LoadError, NullResolver};
use anthill_core::kb::KnowledgeBase;

/// The full library closure with `sort.anthill`'s `EffectExpression` body edited by
/// `patch`, loaded in one call into a fresh KB: the load's errors, or none.
///
/// NOT THE RECIPE, BY NAME (WI-20261008-RAH0Z): the subject is the library's OWN load
/// with one of its declarations changed, which no recipe makes.
fn load_library_with(patch: impl Fn(&str) -> String) -> Vec<LoadError> {
    let mut files = crate::common::collect_anthill_files(&crate::common::stdlib_dir());
    files.extend(crate::common::collect_anthill_files(&crate::common::rust_stl_dir()));
    let mut patched = 0;
    let parsed: Vec<_> = files
        .iter()
        .map(|p| {
            let mut src =
                std::fs::read_to_string(p).unwrap_or_else(|e| panic!("read {}: {e}", p.display()));
            if p.ends_with("prelude/sort.anthill") {
                src = patch(&src);
                patched += 1;
            }
            anthill_core::parse::parse(&src)
                .unwrap_or_else(|e| panic!("parse {}: {e:?}", p.display()))
        })
        .collect();
    assert_eq!(patched, 1, "the library has one `prelude/sort.anthill`");
    let refs: Vec<_> = parsed.iter().collect();
    let mut kb = KnowledgeBase::new();
    match load::load_all(&mut kb, &refs, &NullResolver) {
        Ok(_) => Vec::new(),
        Err(errs) => errs,
    }
}

/// `src` with exactly one occurrence of `old` replaced by `new`.
fn replace_once(src: &str, old: &str, new: &str) -> String {
    assert_eq!(src.matches(old).count(), 1, "`{old}` occurs once in sort.anthill");
    src.replacen(old, new, 1)
}

const MERGE_DECL: &str = "  entity merge(left: EffectExpression, right: EffectExpression)\n";
const GUARDED_DECL: &str = "  entity guarded(label: Type, guard: List[Term])\n";

/// `e` without the file it was located in.
fn unlocated(e: &LoadError) -> &LoadError {
    match e {
        LoadError::Located { inner, .. } => unlocated(inner),
        other => other,
    }
}

/// The drift refusals among `errs`, as `(unclassified, undeclared)`.
fn drift(errs: &[LoadError]) -> Vec<(Vec<String>, Vec<String>)> {
    errs.iter()
        .filter_map(|e| match unlocated(e) {
            LoadError::EffectExpressionDrift {
                unclassified,
                undeclared,
                ..
            } => Some((unclassified.clone(), undeclared.clone())),
            _ => None,
        })
        .collect()
}

/// The errors as their messages, without the source a located one carries.
fn messages(errs: &[LoadError]) -> Vec<String> {
    errs.iter().map(|e| unlocated(e).to_string()).collect()
}

/// THE DEFECT: a seventh constructor declared in the library and not taught to the engine.
/// It loaded, and each reader met it differently. Now the load refuses it, naming it — and
/// that is the only thing the load refuses.
#[test]
fn a_constructor_the_engine_does_not_classify_is_refused_at_load() {
    let errs = load_library_with(|src| {
        replace_once(src, MERGE_DECL, &format!("{MERGE_DECL}  entity widened(label: Type)\n"))
    });
    assert_eq!(
        drift(&errs),
        vec![(vec!["widened".to_string()], Vec::<String>::new())],
        "one drift refusal, naming `widened`: {:#?}",
        messages(&errs)
    );
    assert_eq!(errs.len(), 1, "nothing else is refused: {:#?}", messages(&errs));
    let rendered = unlocated(&errs[0]).to_string();
    assert!(
        rendered.contains("`widened`") && rendered.contains("EffectCtor"),
        "the refusal names the constructor and the table to teach: {rendered}"
    );
}

/// The other way: a constructor the engine builds that the declaration no longer writes.
#[test]
fn a_constructor_the_declaration_drops_is_refused_at_load() {
    let errs = load_library_with(|src| replace_once(src, GUARDED_DECL, ""));
    assert_eq!(
        drift(&errs),
        vec![(Vec::<String>::new(), vec!["guarded".to_string()])],
        "one drift refusal, naming `guarded`: {:#?}",
        messages(&errs)
    );
}

/// CONTROL: the library as shipped declares exactly the table's constructors.
#[test]
fn the_library_as_shipped_matches_the_table() {
    let errs = load_library_with(str::to_string);
    assert!(errs.is_empty(), "the library loads clean: {:#?}", messages(&errs));
}

/// Every constructor the table lists is a symbol before any library loads, so each builder
/// resolves its own: `guarded`'s panicked on such a KB where its siblings' did not. And a
/// term each builds classifies back to its constructor.
#[test]
fn the_bootstrap_registers_every_constructor() {
    let mut kb = KnowledgeBase::new();
    load::register_prelude(&mut kb);
    for &ctor in EffectCtor::ALL {
        assert!(
            kb.try_effect_ctor_sym(ctor).is_some(),
            "`{}` is registered at bootstrap",
            ctor.qualified_name()
        );
    }
    let empty = kb.make_effect_expression_empty_row();
    let label = kb.make_effect_expression_present(empty);
    let built = [
        (EffectCtor::EmptyRow, empty),
        (EffectCtor::Present, label),
        (EffectCtor::Guarded, kb.make_effect_expression_guarded(empty, empty)),
        (EffectCtor::Absent, kb.make_effect_expression_absent(empty)),
        (EffectCtor::Open, kb.make_effect_expression_open(empty)),
        (EffectCtor::Merge, kb.make_effect_expression_merge(label, empty)),
    ];
    assert_eq!(built.len(), EffectCtor::ALL.len(), "one row per constructor");
    for (ctor, term) in built {
        assert_eq!(kb.effect_ctor_of(&term), Some(ctor));
    }
}
