#!/usr/bin/env python3
"""077 S3b step 3 — the back-out switches, one per mechanism, as TEMPORARY source edits.

`apply` puts every switch in the tree, each read from the environment
(`ANTHILL_S3B3_OUT=<tag>`), so one build serves every run; `revert` takes them out again.
Run from the repository root. Tags:

  OB  an operation body's citation hands a column its argument binds the plain dictionary
  IN  a bound with a variable is not read at the type the goal fixes it at
  CO  a literal is not trusted
  NC  a nullary constructor is not trusted
  CG  a construction with no variable is not trusted
  CV  a construction with a variable is not trusted
  TU  a tuple is not trusted
  CL  a call with no variable is not trusted
  EF  a call of an operation that declares an effect is trusted (a raise leaves the call
      unreduced, and nothing refutes it)
  NO  a goal under `not` is not on the path
  QU  a goal under a bounded quantifier is not on the path
  FI  a goal among a `forall … -:`'s consequents is not on the path
  BT  a bounded quantifier's binder is not typed at its list's element type
  GR  an operation body's citation hands its trusted slots on whatever its arguments hold
  ND  a bound the goal fixes at a type with no domain is trusted (the dictionary builder's
      assertion then fails)
  FT  a construction's field read only through the sort's parameters, not as `field_type_at`
      reads a destructured field (the sort at its own parameters, `cons`'s `tail`)
  WD  a construction trusted at a sort whose domain is written (it may list fewer values)
  DV  a call's and an operation body's value trusted at a type a written domain checks
  NA  a variable the clause checked at a narrower type trusted whatever the column's domain
      (a written domain may refute a value of a sort that refines its own)

`restore` reverts the switches where they are in the tree, and does nothing where they are not:
the runner calls it first, so a run cut off is undone by the next start.
"""
import pathlib
import sys

CORE = pathlib.Path('rustland/anthill-core/src')
HELPER = '''
/// TEMPORARY (077 S3b.3 back-outs, `docs/measurements/077-s3b/s3b3-backouts.py`).
pub(crate) fn s3b3_out(tag: &str) -> bool {
    std::env::var("ANTHILL_S3B3_OUT").is_ok_and(|v| v == tag)
}
'''
OUT = 'crate::kb::resolve::s3b3_out'
TC = 'kb/typing/trusted_columns.rs'

EDITS = [
    ('kb/typing/relation.rs',
     '                    if pending.from.is_body()\n',
     f'                    if pending.from.is_body() && !{OUT}("OB")\n'),
    (TC,
     '        let at = column_bound_at_goal(kb, site, callee, &bound)?;\n',
     f'        if {OUT}("IN") {{ return None; }}\n        let at = column_bound_at_goal(kb, site, callee, &bound)?;\n'),
    (TC,
     '            Expr::Const(lit) => {\n',
     f'            Expr::Const(_) if {OUT}("CO") => false,\n            Expr::Const(lit) => {{\n'),
    (TC,
     '            Expr::Ref(ctor) if kb.entity_field_types(*ctor).is_some_and(|f| f.is_empty()) => {\n',
     f'            Expr::Ref(ctor) if kb.entity_field_types(*ctor).is_some_and(|f| f.is_empty()) => {{\n                if {OUT}("NC") {{ return false; }}\n'),
    (TC,
     '                Some((ctor, pos_args, named_args)) if kb.sort_of_constructor(ctor).is_some() => {\n',
     f'                Some((ctor, pos_args, named_args)) if kb.sort_of_constructor(ctor).is_some() => {{\n'
     f'                    if {OUT}(if holds_a_variable(arg) {{ "CV" }} else {{ "CG" }}) {{ return false; }}\n'),
    (TC,
     '            Expr::TupleLit { positional, named } => {\n',
     f'            Expr::TupleLit {{ .. }} if {OUT}("TU") => false,\n            Expr::TupleLit {{ positional, named }} => {{\n'),
    (TC,
     '                Some((op, _, _)) if !holds_a_variable(arg) => {\n',
     f'                Some((op, _, _)) if !holds_a_variable(arg) && !{OUT}("CL") => {{\n'),
    (TC,
     '                    if !info.type_params.is_empty() || !info.effects.is_empty() {\n',
     f'                    if !info.type_params.is_empty() || (!info.effects.is_empty() && !{OUT}("EF")) {{\n'),
    (TC,
     '                (Some(BuiltinTag::Not), [negand]) => vec![(vec![Rc::clone(negand)], None)],\n',
     f'                (Some(BuiltinTag::Not), [negand]) if !{OUT}("NO") => vec![(vec![Rc::clone(negand)], None)],\n'),
    (TC,
     '                (Some(BuiltinTag::ForallIn | BuiltinTag::SomeIn), [binder, collection, body]) => {\n',
     f'                (Some(BuiltinTag::ForallIn | BuiltinTag::SomeIn), [binder, collection, body]) if !{OUT}("QU") => {{\n'),
    (TC,
     '                (Some(BuiltinTag::ForallImpl), [_, _, consequents]) => vec![(tuple_goals(kb, consequents), None)],\n',
     f'                (Some(BuiltinTag::ForallImpl), [_, _, consequents]) if !{OUT}("FI") => vec![(tuple_goals(kb, consequents), None)],\n'),
    (TC,
     '            for (binder, collection) in &path.binders {\n                if types.contains_key(binder) {\n',
     f'            for (binder, collection) in &path.binders {{\n                if types.contains_key(binder) || {OUT}("BT") {{\n'),
    ('eval/eval.rs',
     '            .all(|v| self.kb.value_is_ground_no_subst(v));\n',
     f'            .all(|v| self.kb.value_is_ground_no_subst(v)) || {OUT}("GR");\n'),
    (TC,
     '        if !bound_is_fillable(kb, at_term) || !evidence.conforms(kb, &arg, &at) {\n',
     f'        if (!bound_is_fillable(kb, at_term) && !{OUT}("ND")) || !evidence.conforms(kb, &arg, &at) {{\n'),
    (TC,
     '            let field_ty = match field_type_at(kb, sort, field_ty, ty, &args) {\n',
     f'            let field_ty = match (!{OUT}("FT")).then(|| field_type_at(kb, sort, field_ty, ty, &args)).flatten() {{\n'),
    (TC,
     '            .is_some_and(|entry| matches!(entry.kind, crate::kb::fill_derive::SortDomainKind::Derived))\n',
     f'            .is_some_and(|entry| matches!(entry.kind, crate::kb::fill_derive::SortDomainKind::Derived) || {OUT}("WD"))\n'),
    (TC,
     'pub(super) fn domain_holds_every_value(kb: &mut KnowledgeBase, ty: &Value) -> bool {\n',
     f'pub(super) fn domain_holds_every_value(kb: &mut KnowledgeBase, ty: &Value) -> bool {{\n    if {OUT}("DV") {{ return true; }}\n'),
    (TC,
     '                crate::kb::term_view::views_structurally_equal(kb, &established, ty) || domain_holds_every_value(kb, ty)\n',
     f'                crate::kb::term_view::views_structurally_equal(kb, &established, ty) || {OUT}("NA") || domain_holds_every_value(kb, ty)\n'),
]


def apply():
    for path, old, new in EDITS:
        p = CORE / path
        s = p.read_text()
        assert s.count(old) == 1, (path, old)
        p.write_text(s.replace(old, new))
    p = CORE / 'kb/resolve.rs'
    p.write_text(p.read_text() + HELPER)


def applied():
    return HELPER in (CORE / 'kb/resolve.rs').read_text()


def restore():
    if applied():
        revert()


def revert():
    p = CORE / 'kb/resolve.rs'
    s = p.read_text()
    assert s.count(HELPER) == 1
    p.write_text(s.replace(HELPER, ''))
    for path, old, new in reversed(EDITS):
        p = CORE / path
        s = p.read_text()
        assert s.count(new) == 1, (path, new)
        p.write_text(s.replace(new, old))


if __name__ == '__main__':
    {'apply': apply, 'revert': revert, 'restore': restore}[sys.argv[1]]()
