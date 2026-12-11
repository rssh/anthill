#!/usr/bin/env python3
"""077 S3b step 5 — the back-out switches, one per mechanism, as TEMPORARY source edits.

`apply` puts every switch in the tree, each read from the environment
(`ANTHILL_S3B5_OUT=<tag>`), so one build serves every run; `revert` takes them out again.
Run from the repository root. Tags:

  C  no check-only column: a column the typing types at a type with no variable gets no bound,
     as before step 5
  N  a check-only column's `check` is dropped at an unbound argument: only a value the caller
     hands in is checked
  G  a check-only column is filled as well: its guard and its fill beside the `check`
  E  a check-only column is evidence for every callee column, a callee's with a fill too
  X  a check-only column is evidence for no callee column
  L  a clause a later load gave the relation looks its reads up in a woven citation's slots
  S  the SMT emitter reads a check-only column's bound as a typed head variable

`restore` reverts the switches where they are in the tree, and does nothing where they are not:
the runner calls it first, so a run cut off is undone by the next start.
"""
import pathlib
import sys

RUST = pathlib.Path('rustland')
HELPER = '''
/// TEMPORARY (077 S3b.5 back-outs, `docs/measurements/077-s3b/s3b5-backouts.py`).
pub(crate) fn s3b5_out(tag: &str) -> bool {
    static OUT: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    OUT.get_or_init(|| std::env::var("ANTHILL_S3B5_OUT").ok()).as_deref() == Some(tag)
}
'''
OUT = 'crate::kb::resolve::s3b5_out'
RES = 'anthill-core/src/kb/resolve.rs'
RULES = 'anthill-core/src/kb/typing/rules.rs'
TRUST = 'anthill-core/src/kb/typing/trusted_columns.rs'
KB = 'anthill-core/src/kb/mod.rs'

EDITS = [
    (RULES,
     '            if check_only_column_type(kb, ty) {\n',
     f'            if !{OUT}("C") && check_only_column_type(kb, ty) {{\n'),
    (RULES,
     '                bounds.push((d, ty.clone()));\n                check_only.push(d);\n',
     f'                bounds.push((d, ty.clone()));\n                if !{OUT}("G") {{ check_only.push(d); }}\n'),
    (RES,
     '    let ColumnTests::Filled { guard, check, fill } = column.tests else {\n        return [None, None];\n    };\n',
     '    let ColumnTests::Filled { guard, check, fill } = column.tests else {\n'
     f'        if {OUT}("N") {{\n'
     '            let ColumnTests::CheckOnly { check } = column.tests else { unreachable!() };\n'
     '            let Some(Expr::Apply { pos_args, .. }) = opened[check].as_expr() else { unreachable!() };\n'
     '            let x = kb.walk_arg(Some(ViewItem::Node(Rc::clone(&pos_args[1]))), subst).expect("the value");\n'
     '            if kb.value_global_var(&x).is_some() { return [Some(check), None]; }\n'
     '        }\n'
     '        return [None, None];\n    };\n'),
    (RES,
     '    if offset + counts[at].1 > dicts.len() {\n',
     f'    if offset + counts[at].1 > dicts.len() && !{OUT}("L") {{\n'),
    (TRUST,
     '        if kb.is_check_only_bound(callee, column) {\n',
     f'        if kb.is_check_only_bound(callee, column) || {OUT}("E") {{\n'),
    (TRUST,
     '            checked.insert(*d, ty);\n',
     f'            if !({OUT}("X") && kb.is_check_only_bound(rid, *d)) {{ checked.insert(*d, ty); }}\n'),
    (KB,
     '                .filter(|(d, _)| !rule.check_only_bounds.contains(d))\n',
     f'                .filter(|(d, _)| !rule.check_only_bounds.contains(d) || {OUT}("S"))\n'),
]


def apply():
    for path, old, new in EDITS:
        p = RUST / path
        s = p.read_text()
        assert s.count(old) == 1, (path, old)
        p.write_text(s.replace(old, new))
    p = RUST / RES
    p.write_text(p.read_text() + HELPER)


def applied():
    return HELPER in (RUST / RES).read_text()


def restore():
    if applied():
        revert()


def revert():
    p = RUST / RES
    s = p.read_text()
    assert s.count(HELPER) == 1
    p.write_text(s.replace(HELPER, ''))
    for path, old, new in reversed(EDITS):
        p = RUST / path
        s = p.read_text()
        assert s.count(new) == 1, (path, new)
        p.write_text(s.replace(new, old))


if __name__ == '__main__':
    {'apply': apply, 'revert': revert, 'restore': restore}[sys.argv[1]]()
