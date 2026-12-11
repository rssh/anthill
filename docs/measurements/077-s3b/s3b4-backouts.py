#!/usr/bin/env python3
"""077 S3b step 4 — the back-out switches, one per mechanism, as TEMPORARY source edits.

`apply` puts every switch in the tree, each read from the environment
(`ANTHILL_S3B4_OUT=<tag>`), so one build serves every run; `revert` takes them out again.
Run from the repository root. Tags:

  K  step 4 backed out: a call that is not trusted runs the guard in front and the fill after,
     whatever its argument (the last commit's front)
  B  a complete (ground) argument keeps its fill
  G  an argument with an unbound part counts as complete: it runs no fill
  S  an unbound argument runs the `check` in front, not the guard
  A  a bound value's `check` enters the waiting clause, not its cases
  R  a derived `check` case's own dictionary read runs as a goal
  T  a trusted call runs its column's `check` (it drops the guard and the fill only)
  W  a waiting answer's residual prints every goal of a typed column, the guard and the `check`
     both
  N  the SMT emitter names the variables of every goal of an inlined clause, the goals it
     passes over included

`restore` reverts the switches where they are in the tree, and does nothing where they are not:
the runner calls it first, so a run cut off is undone by the next start.
"""
import pathlib
import sys

RUST = pathlib.Path('rustland')
HELPER = '''
/// TEMPORARY (077 S3b.4 back-outs, `docs/measurements/077-s3b/s3b4-backouts.py`).
pub(crate) fn s3b4_out(tag: &str) -> bool {
    static OUT: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    OUT.get_or_init(|| std::env::var("ANTHILL_S3B4_OUT").ok()).as_deref() == Some(tag)
}
'''
OUT = 'crate::kb::resolve::s3b4_out'
RES = 'anthill-core/src/kb/resolve.rs'
SMT = 'anthill-smt-gen/src/lib.rs'

EDITS = [
    (RES,
     '    let Some(Expr::Apply { pos_args, .. }) = opened[column.fill].as_expr() else {\n'
     '        unreachable!("a typed column\'s fill is an application");\n    };\n',
     f'    if {OUT}("K") {{ return [Some(column.check), None]; }}\n'
     '    let Some(Expr::Apply { pos_args, .. }) = opened[column.fill].as_expr() else {\n'
     '        unreachable!("a typed column\'s fill is an application");\n    };\n'),
    (RES,
     '    if kb.value_global_var(&x).is_some() {\n        [Some(column.check), None]\n'
     '    } else if kb.value_is_ground(&x, subst) {\n',
     f'    if kb.value_global_var(&x).is_some() && !{OUT}("S") {{\n        [Some(column.check), None]\n'
     f'    }} else if (kb.value_is_ground(&x, subst) || ({OUT}("G") && kb.value_global_var(&x).is_none())) && !{OUT}("B") {{\n'),
    (RES,
     '                let x_bound = self\n',
     f'                let x_bound = !{OUT}("A") && self\n'),
    (RES,
     '    if !kb.is_derived_fill_relation(functor) && !kb.is_derived_check_case_relation(functor) {\n',
     f'    if !kb.is_derived_fill_relation(functor) && (!kb.is_derived_check_case_relation(functor) || {OUT}("R")) {{\n'),
    (RES,
     '                column_goals_dropped.extend([column.guard, column.check, column.fill]);\n',
     f'                column_goals_dropped.extend([column.guard, column.check, column.fill].into_iter().filter(|&g| !({OUT}("T") && g == column.check)));\n'),
    (RES,
     '            .flat_map(|column| untrusted_column_drops(kb, column, &fresh_nodes, subst).into_iter().flatten())\n',
     f'            .flat_map(|column| untrusted_column_drops(kb, column, &fresh_nodes, subst).into_iter().flatten().filter(|_| !{OUT}("W")))\n'),
    (SMT,
     '            .filter(|g| !is_typed_head_domain_goal(kb, g) && !is_inferred_requirement_read(kb, g));\n',
     '            .filter(|g| std::env::var("ANTHILL_S3B4_OUT").is_ok_and(|v| v == "N")\n'
     '                || (!is_typed_head_domain_goal(kb, g) && !is_inferred_requirement_read(kb, g)));\n'),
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
