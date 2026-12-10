#!/usr/bin/env python3
"""077 S3b step 1 — the back-out switches, one per mechanism, as TEMPORARY source edits.

`apply` puts every switch in the tree, each read from the environment
(`ANTHILL_S3B1_OUT=<tag>`), so one build serves every run; `revert` takes them out again.
Run from the repository root. Tags:

  D  no `check` cases derived beside `fill`'s (constructors, `Bool`)
  W  the waiting clause asks no `nonvar` first
  H  the waiting clause hands the cases no dictionary
  A  no `check` derived from a written `fill`
  R  a copied case's recursion left a call of `fill`
  M  a copied case's condition `fill` left `fill`
  K  no waiting clause emitted for a conditional written domain
  O  a block's own `check` not read
  V  `check` at a requirement woven as any rule member (`apply_member`)
  L  a conditional block's `check` relations not lowered with it
  Y  a block's `check` arity not checked
  G  the waiting clause's case goal written plain where the cases read nothing (no marker)
  C  a written domain's `check` copy reports its refusals where the clause it copies drew one
     too (the typer's and the routing's)
  Rg `check` and its cases not recorded as the sort's own domain relations
  B  a copied case not given its clause's written bounds
  WC a block's own `check` dispatched as written, with no waiting clause in front (the second
     review, 2026-12-10)
  WR a block's own `check`'s calls of itself left calls of it, not of the waiting clause
  TC a refused block's derived `check` left in when the block is taken out
  N  the derivation's `check` relations printed by their internal names

`restore` reverts the switches where they are in the tree, and does nothing where they are not:
the runner calls it first, so a run cut off is undone by the next start.
"""
import pathlib
import sys

CORE = pathlib.Path('rustland/anthill-core/src')
HELPER = '''
/// TEMPORARY (077 S3b.1 back-outs, `docs/measurements/077-s3b/s3b1-backouts.py`).
pub(crate) fn s3b1_out(tag: &str) -> bool {
    std::env::var("ANTHILL_S3B1_OUT").is_ok_and(|v| v == tag)
}
'''

EDITS = [
    ('kb/fill_derive.rs',
     '        for (relation, goals, prefix) in [(entry.fill, fills, "domain"), (cases, checks, "check")] {',
     '        for (relation, goals, prefix) in [(entry.fill, fills, "domain"), (cases, checks, "check")].into_iter().filter(|(r, _, _)| !(s3b1_out("D") && *r == cases)) {'),
    ('kb/fill_derive.rs',
     '        for (relation, prefix) in [(fill, "domain"), (cases, "check")] {',
     '        for (relation, prefix) in [(fill, "domain"), (cases, "check")].into_iter().filter(|(r, _)| !(s3b1_out("D") && *r == cases)) {'),
    ('kb/fill_derive.rs',
     '    let mut body = vec![pos_fn(kb, wait.nonvar, &[x])];',
     '    let mut body = if s3b1_out("W") { Vec::new() } else { vec![pos_fn(kb, wait.nonvar, &[x])] };'),
    ('kb/fill_derive.rs',
     '    let reading = if case_reads > 0 {',
     '    let reading = if case_reads > 0 && !s3b1_out("H") {'),
    ('kb/fill_derive.rs',
     '                None => derive_written_check(kb, job.sort, &entry),',
     '                None => if !s3b1_out("A") { derive_written_check(kb, job.sort, &entry) },'),
    ('kb/fill_derive.rs',
     '            let check_rel = check_symbol(kb, job.sort);',
     '            let check_rel = match check { Some(w) if s3b1_out("WC") => w, _ => check_symbol(kb, job.sort) };'),
    ('kb/fill_derive.rs',
     '                check_reads: 0,\n                check_cases: Some(cases),\n                params: job.params.clone(),',
     '                check_reads: 0,\n                check_cases: if s3b1_out("WC") && check.is_some() { None } else { Some(cases) },\n                params: job.params.clone(),'),
    ('kb/fill_derive.rs',
     '                Some(written) => wait_in_written_check(kb, fill, written, check_rel),',
     '                Some(written) => if !s3b1_out("WC") && !s3b1_out("WR") { wait_in_written_check(kb, fill, written, check_rel) },'),
    ('kb/fill_derive.rs',
     '            if unconditional {\n                let wait = WaitSyms::resolve(kb);',
     '            if unconditional && !(s3b1_out("WC") && check.is_some()) {\n                let wait = WaitSyms::resolve(kb);'),
    ('kb/load.rs',
     '                    take_out_derived_check(kb, job.provider, &taken);',
     '                    if !super::fill_derive::s3b1_out("TC") { take_out_derived_check(kb, job.provider, &taken); }'),
    ('kb/fill_derive.rs',
     '    internal_symbol(kb, sort, "__check", "check")',
     '    internal_symbol(kb, sort, "__check", if s3b1_out("N") { "__check" } else { "check" })'),
    ('kb/fill_derive.rs',
     '    internal_symbol(kb, sort, "__checkCase", "checkCase")',
     '    internal_symbol(kb, sort, "__checkCase", if s3b1_out("N") { "__checkCase" } else { "checkCase" })'),
    ('kb/fill_derive.rs',
     '    renames.insert(kb.canonical_sym(entry.fill), entry.check);',
     '    if !s3b1_out("R") { renames.insert(kb.canonical_sym(entry.fill), entry.check); }'),
    ('kb/fill_derive.rs',
     '        if self.fill != Some(kb.canonical_sym(functor)) {',
     '        if s3b1_out("M") || self.fill != Some(kb.canonical_sym(functor)) {'),
    ('kb/typing/sorts.rs',
     '    crate::kb::fill_derive::emit_written_check_waits(kb);',
     '    if !crate::kb::fill_derive::s3b1_out("K") { crate::kb::fill_derive::emit_written_check_waits(kb); }'),
    ('kb/load.rs',
     '                            check: block_check,',
     '                            check: block_check.filter(|_| !super::fill_derive::s3b1_out("O")),'),
    ('kb/typing/block_members.rs',
     '    if check == Some(kb.canonical_sym(member)) {',
     '    if !crate::kb::fill_derive::s3b1_out("V") && check == Some(kb.canonical_sym(member)) {'),
    ('kb/typing/block_members.rs',
     '                if let Some(check) = syms.check_member {',
     '                if let Some(check) = syms.check_member.filter(|_| !crate::kb::fill_derive::s3b1_out("L")) {'),
    ('kb/load.rs',
     '            let not_one_ary = [Some(fill), block_check].into_iter()',
     '            let not_one_ary = [Some(fill), block_check.filter(|_| !super::fill_derive::s3b1_out("Y"))].into_iter()'),
    ('kb/fill_derive.rs',
     '    body.push(pos_fn(kb, wait.within, &marker));',
     '    if s3b1_out("G") && marker.len() == 2 { body.push(marker[0]); } else { body.push(pos_fn(kb, wait.within, &marker)); }'),
    ('kb/typing/rules.rs',
     '        let reports = !kb.is_clause_of_a_refused_load(rid) && !copied_clause_drew;',
     '        let reports = !kb.is_clause_of_a_refused_load(rid) && (crate::kb::fill_derive::s3b1_out("C") || !copied_clause_drew);'),
    ('kb/typing/rule_goal_routes.rs',
     '            Some(original) => held.push((original, own)),\n            None => {',
     '            Some(original) if !crate::kb::fill_derive::s3b1_out("C") => held.push((original, own)),\n            _ => {'),
    ('kb/fill_derive.rs',
     '    if !bounds.is_empty() {\n        kb.install_rule_type_bounds(copy, &bounds);',
     '    if !bounds.is_empty() && !s3b1_out("B") {\n        kb.install_rule_type_bounds(copy, &bounds);'),
    ('kb/mod.rs',
     '        self.fill_relations.insert(entry.check, canon);\n        if let Some(cases) = entry.check_cases {',
     '        if !fill_derive::s3b1_out("Rg") { self.fill_relations.insert(entry.check, canon); }\n        if let Some(cases) = entry.check_cases.filter(|_| !fill_derive::s3b1_out("Rg")) {'),
]


def apply():
    for path, old, new in EDITS:
        p = CORE / path
        s = p.read_text()
        assert s.count(old) == 1, (path, old)
        p.write_text(s.replace(old, new))
    p = CORE / 'kb/fill_derive.rs'
    p.write_text(p.read_text() + HELPER)


def applied():
    return HELPER in (CORE / 'kb/fill_derive.rs').read_text()


def restore():
    if applied():
        revert()


def revert():
    p = CORE / 'kb/fill_derive.rs'
    s = p.read_text()
    assert s.count(HELPER) == 1
    p.write_text(s.replace(HELPER, ''))
    for path, old, new in EDITS:
        p = CORE / path
        s = p.read_text()
        assert s.count(new) == 1, (path, new)
        p.write_text(s.replace(new, old))


if __name__ == '__main__':
    {'apply': apply, 'revert': revert, 'restore': restore}[sys.argv[1]]()
