#!/usr/bin/env python3
"""077 S3b step 6b++ — the back-out switches, one per mechanism, as TEMPORARY source edits.

`apply` puts every switch in the tree, each read from the environment (`S3B6PP_BO=<tag>`), so
one build serves every run; `revert` takes them out again. Run from the repository root. Tags:

  C  a derived sort's conditions are only the parameters some field fills, as before the step
  K  a sort with constructors leaves its constructor parameters (`F` of `Tag[F[T]]`) out of the
     domain job, so its provider holds nothing there
  O  a parameter a named requirement introduces (`SortedSet`'s `O`) is a condition too, asked
     for its `SortDomain`
  1  no one-value provider: a value written in a bracket (`N = 3`) has no provider
  E  no effect provider: an effect has no `SortDomain`, so neither has a row that names one
  R  a row that is one row variable (`@ E`) reads as open, as before the step
  X  an effect that leaves its payload open (`{Error}`) has a provider, its payload unwritten
  G  a spec goal at a sort's own parameter is not lowered through the sort's requirement
  H  `__has_domain` holds whatever the evidence
  D  a `.domain` goal of a sort with no domain is not refused at load
  P  the run-time whole-type test reads the provider's sort alone, not the types it holds
  W  a read at a whole-type test (`Marker[T = A]`) is taken whole, not built from `A`'s

`revert` asserts each switch is where `apply` put it; `apply` asserts each site is as committed.
"""
import pathlib
import sys

RUST = pathlib.Path('rustland/anthill-core/src/kb')
HELPER = '''
/// TEMPORARY — 077 S3b.6b++ back-out switches, removed after the measurement.
pub(crate) fn s3b6pp_backout(letter: &str) -> bool {
    std::env::var("S3B6PP_BO").is_ok_and(|v| v.split(',').any(|x| x == letter))
}
'''
BO = 'crate::kb::s3b6pp_backout'

EDITS = [
    ('typing/synth.rs',
     'fn one_value_instance(kb: &mut KnowledgeBase, goal: &SortGoal) -> Option<ResolutionResult> {\n',
     'fn one_value_instance(kb: &mut KnowledgeBase, goal: &SortGoal) -> Option<ResolutionResult> {\n'
     f'    if {BO}("1") {{\n        return None;\n    }}\n'),
    ('typing/relation.rs',
     '    if is_denoted_type(kb, &ty) {\n        return one_value_provider_term(kb, syms, &ty);\n',
     f'    if is_denoted_type(kb, &ty) && !{BO}("1") {{\n        return one_value_provider_term(kb, syms, &ty);\n'),
    ('fill_derive.rs',
     '        .map(|c| (kb.canonical_sort_sym(c.job.sort), condition_params(kb, c.job.sort, &c.job.params)))\n',
     '        .map(|c| {\n'
     '            let mut conds = condition_params(kb, c.job.sort, &c.job.params);\n'
     f'            if {BO}("C") {{\n'
     '                conds.retain(|&j| {\n'
     '                    c.job.ctors.iter().any(|ctor| {\n'
     '                        ctor.fields.iter().any(|&(_, t)| term_mentions_params(kb, t, std::slice::from_ref(&c.job.params[j])))\n'
     '                    })\n'
     '                });\n'
     '            }\n'
     '            (kb.canonical_sort_sym(c.job.sort), conds)\n'
     '        })\n'),
    ('fill_derive.rs',
     '    if crate::kb::typing::is_registered_effect_kind(kb, job.sort) {\n'
     '        derive_type_test(kb, job, fill, SortDomainKind::Effect);\n',
     '    if crate::kb::typing::is_registered_effect_kind(kb, job.sort) {\n'
     f'        if {BO}("E") {{\n            return;\n        }}\n'
     '        derive_type_test(kb, job, fill, SortDomainKind::Effect);\n'),
    ('fill_derive.rs',
     '    let binders: HashSet<Symbol> = crate::kb::typing::sort_domain_binder_slots(kb, sort)\n'
     '        .into_iter()\n'
     '        .map(|(key, _, _)| key)\n'
     '        .collect();\n',
     f'    let binders: HashSet<Symbol> = if {BO}("O") {{\n'
     '        HashSet::new()\n'
     '    } else {\n'
     '        crate::kb::typing::sort_domain_binder_slots(kb, sort)\n'
     '            .into_iter()\n'
     '            .map(|(key, _, _)| key)\n'
     '            .collect()\n'
     '    };\n'),
    ('typing/rule_dispatch.rs',
     '    if kb.rules_by_functor_iter(*functor).next().is_none() {\n'
     '        if let Some(e) = domain_value_face_refusal(kb, *functor, Some(occ.span.span)) {\n',
     f'    if kb.rules_by_functor_iter(*functor).next().is_none() && !{BO}("D") {{\n'
     '        if let Some(e) = domain_value_face_refusal(kb, *functor, Some(occ.span.span)) {\n'),
    ('typing/effects.rs',
     '        Some((present, tails, absent)) if present.is_empty() && absent.is_empty() && tails.len() == 1 => {\n'
     '            EffectRow::Tail(tails[0])\n',
     '        Some((present, tails, absent))\n'
     f'            if present.is_empty() && absent.is_empty() && tails.len() == 1 && !{BO}("R") =>\n'
     '        {\n'
     '            EffectRow::Tail(tails[0])\n'),
    ('typing/effects.rs',
     'pub(crate) fn effect_leaves_a_parameter_open(kb: &KnowledgeBase, label: &Value) -> bool {\n',
     'pub(crate) fn effect_leaves_a_parameter_open(kb: &KnowledgeBase, label: &Value) -> bool {\n'
     f'    if {BO}("X") {{\n        return false;\n    }}\n'),
    ('load.rs',
     '            self.collect_domain_job(&entities, sort_functor, type_test_params, Some(domain_params), s.span);\n',
     f'            let job_params = if {BO}("K") {{ domain_params.clone() }} else {{ type_test_params }};\n'
     '            self.collect_domain_job(&entities, sort_functor, job_params, Some(domain_params), s.span);\n'),
    ('resolve.rs',
     '        if bindings.is_empty() {\n            return ProviderType::Type(base);\n',
     f'        if bindings.is_empty() || {BO}("P") {{\n            return ProviderType::Type(base);\n'),
    ('resolve.rs',
     '    fn builtin_has_domain(&mut self, goal: &Value, subst: &Substitution) -> BuiltinResult {\n',
     '    fn builtin_has_domain(&mut self, goal: &Value, subst: &Substitution) -> BuiltinResult {\n'
     f'        if {BO}("H") {{\n            return BuiltinResult::Success;\n        }}\n'),
    ('typing/rule_goal_routes.rs',
     '    refused: &mut Vec<(TypeError, Option<crate::span::SourceId>)>,\n'
     ') {\n'
     '    let Some(sort_domain) = kb.try_resolve_symbol(SORT_DOMAIN_SPEC) else {\n',
     '    refused: &mut Vec<(TypeError, Option<crate::span::SourceId>)>,\n'
     ') {\n'
     f'    if {BO}("G") {{\n        return;\n    }}\n'
     '    let Some(sort_domain) = kb.try_resolve_symbol(SORT_DOMAIN_SPEC) else {\n'),
    ('typing/rule_goal_routes.rs',
     'fn missing_domain_vars(kb: &mut KnowledgeBase, fd: Symbol, rid: RuleId, at: &Value) -> Option<Vec<Var>> {\n',
     'fn missing_domain_vars(kb: &mut KnowledgeBase, fd: Symbol, rid: RuleId, at: &Value) -> Option<Vec<Var>> {\n'
     f'    if {BO}("W") {{\n'
     '        let head = match at.head(kb) {\n'
     '            ViewHead::Functor { functor, .. } => Some(functor),\n'
     '            ViewHead::Ident(s) => Some(s),\n'
     '            _ => None,\n'
     '        };\n'
     '        if head.and_then(|h| kb.sort_domain(h)).is_some_and(|e| e.kind == crate::kb::fill_derive::SortDomainKind::TypeTest) {\n'
     '            return None;\n'
     '        }\n'
     '    }\n'),
]


def swap(old_new):
    for rel, old, new in old_new:
        path = RUST / rel
        text = path.read_text()
        count = text.count(old)
        if count != 1:
            sys.exit(f'{rel}: expected one site, found {count}:\n{old}')
        path.write_text(text.replace(old, new))


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else ''
    mod_rs = RUST / 'mod.rs'
    if mode == 'apply':
        swap(EDITS)
        mod_rs.write_text(mod_rs.read_text() + HELPER)
    elif mode == 'revert':
        swap([(rel, new, old) for rel, old, new in EDITS])
        text = mod_rs.read_text()
        if not text.endswith(HELPER):
            sys.exit('mod.rs: the helper is not at the end of the file')
        mod_rs.write_text(text[: -len(HELPER)])
    else:
        sys.exit('usage: s3b6pp-backouts.py apply|revert')


if __name__ == '__main__':
    main()
