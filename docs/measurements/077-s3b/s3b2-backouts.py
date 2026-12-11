#!/usr/bin/env python3
"""077 S3b step 2 — the back-out switches, one per mechanism, as TEMPORARY source edits.

`apply` puts every switch in the tree, each read from the environment
(`ANTHILL_S3B2_OUT=<tag>`), so one build serves every run; `revert` takes them out again.
Run from the repository root. Tags:

  T   the written kernel test not refused (`refuse_written_type_test` passes every goal)
  S   the outer-type test's goal not stamped by the pass that builds it
  ND  a concrete type's `check` named without asking for a `SortDomain` there
  UW  a sort with a parameter left unwritten said to hold a variable
  SP  an infix term spanned by its operands again, not by its node
  BH  a clause whose head is the kernel's type test not refused
  BB  a block's check at the sort's parameter lowered as a sort rule's (review of step 2)
  NC  `check` at a type with no variable narrows nothing
  NP  `check` at the enclosing sort's parameter narrows nothing
  WR  a lowered `check` read as the dispatch it is, not as the goal written in its place
  PL  `check` at the enclosing sort's parameter not lowered
  CP  a citation's sort-parameter slot not pinned to what the citation writes there
  QC  a query's converter reads no bracket on a relation's goal
  QB  the loader refuses a query's bracket on a relation's goal before conversion, as before
  QL  a query's rule-member goals not lowered
  WI  a query's unread bracket said to be in "a rule body"
  FP  `fill` at the sort's parameter refused without naming the typed column
  BK  a provision block's clause read as a sort's own: its parameter's `fill` names the typed
      column, not a condition of the provision
  QS  a query's typed variable at a spec not refused where the query is typed
  R1  S3.5e's R1 again: the `domain` builtin binds a bound's variables to the value's type —
      measured to say which rows still reach it once no program writes the goal
  OV  not a back-out: a panic wherever the builtin would bind a bound's variable to the value's
      type, which R1 binds — measured to say whether any row still asks the test at such a bound

`restore` reverts the switches where they are in the tree, and does nothing where they are not:
the runner calls it first, so a run cut off is undone by the next start.
"""
import pathlib
import sys

CORE = pathlib.Path('rustland/anthill-core/src')
HELPER = '''
/// TEMPORARY (077 S3b.2 back-outs, `docs/measurements/077-s3b/s3b2-backouts.py`).
pub(crate) fn s3b2_out(tag: &str) -> bool {
    std::env::var("ANTHILL_S3B2_OUT").is_ok_and(|v| v == tag)
}
'''
OUT = 'crate::kb::fill_derive::s3b2_out'

EDITS = [
    ('kb/typing/rule_constraints.rs',
     '    ) || occ.synthesized_by().is_some()\n',
     f'    ) || occ.synthesized_by().is_some() || {OUT}("T")\n'),
    ('kb/fill_derive.rs',
     '        .map(|goal| {\n            let expr = goal.as_expr().expect("a goal built from a term is an expression").clone();\n',
     '        .map(|goal| {\n            if s3b2_out("S") { return goal; }\n            let expr = goal.as_expr().expect("a goal built from a term is an expression").clone();\n'),
    ('kb/typing/rule_constraints.rs',
     '            Err(_) => Err(NoCheck::NoSortDomain),\n',
     f'            Err(_) if {OUT}("ND") => Ok(()),\n            Err(_) => Err(NoCheck::NoSortDomain),\n'),
    ('kb/typing/rule_constraints.rs',
     '        if !unwritten.is_empty() {\n',
     f'        if !unwritten.is_empty() && !{OUT}("UW") {{\n'),
    ('parse/convert.rs',
     '                    Ok(tid) if self.terms.allocated_since(tid, before) => {\n',
     f'                    Ok(tid) if self.terms.allocated_since(tid, before) && !{OUT}("SP") => {{\n'),
    ('kb/load.rs',
     '        if !matches!(\n            self.kb.builtin_of(functor),\n            Some(\n                crate::kb::resolve::BuiltinTag::TypeDomain\n',
     f'        if {OUT}("BH") || !matches!(\n            self.kb.builtin_of(functor),\n            Some(\n                crate::kb::resolve::BuiltinTag::TypeDomain\n'),
    ('kb/typing/block_members.rs',
     '    if relation.is_some_and(|r| kb.is_block_rule(r)) || kb.written_check_copy_of(rid).is_some() {\n',
     f'    if !{OUT}("BB") && (relation.is_some_and(|r| kb.is_block_rule(r)) || kb.written_check_copy_of(rid).is_some()) {{\n'),
    ('kb/typing/rule_constraints.rs',
     '    if !at_parameter && !super::rule_goal_routes::instance_is_concrete(kb, &ty) {\n',
     f'    if (!at_parameter && {OUT}("NC")) || (at_parameter && {OUT}("NP")) {{\n        return;\n    }}\n'
     '    if !at_parameter && !super::rule_goal_routes::instance_is_concrete(kb, &ty) {\n'),
    ('kb/typing/rule_constraints.rs',
     '                while let Some(from) = written.synthesized_from() {\n',
     f'                while let Some(from) = written.synthesized_from().filter(|_| !{OUT}("WR")) {{\n'),
    ('kb/typing/block_members.rs',
     '                    if let Some(lowered) = lower_parameter_check_goal(kb, rid, &site, &mut param_reads) {\n',
     f'                    if let Some(lowered) = lower_parameter_check_goal(kb, rid, &site, &mut param_reads).filter(|_| !{OUT}("PL")) {{\n'),
    ('kb/typing/relation.rs',
     '        if !fresh.is_empty() && !param_slots.is_empty() {\n',
     f'        if !fresh.is_empty() && !param_slots.is_empty() && !{OUT}("CP") {{\n'),
    ('kb/load.rs',
     '            let relation_receiver = !goal_receiver && has_receiver && query_goal_bracket_reader(kb, kb_functor);\n',
     f'            let relation_receiver = !goal_receiver && has_receiver && query_goal_bracket_reader(kb, kb_functor) && !{OUT}("QC");\n'),
    ('kb/load.rs',
     '                // 077 S3b step 2 — on a relation the converter reads it, as a rule body does.\n                && !cites_a_relation\n',
     f'                // 077 S3b step 2 — on a relation the converter reads it, as a rule body does.\n                && (!cites_a_relation || {OUT}("QB"))\n'),
    ('kb/typing/rule_goal_routes.rs',
     '    let walked = lower_query_member_goals(kb, walked, &mut refused);\n',
     f'    let walked = if {OUT}("QL") {{ walked }} else {{ lower_query_member_goals(kb, walked, &mut refused) }};\n'),
    ('kb/typing/rule_goal_routes.rs',
     '    refuse_unread_brackets(kb, query, &sites, true, WrittenIn::Query, &mut refused);\n',
     f'    refuse_unread_brackets(kb, query, &sites, true, if {OUT}("WI") {{ WrittenIn::Clause {{ of_a_block: false }} }} else {{ WrittenIn::Query }}, &mut refused);\n'),
    ('kb/typing/rule_goal_routes.rs',
     '                (true, true, Some(_)) if at_sort_parameter && !matches!(written_in, WrittenIn::Clause { of_a_block: true }) => "; a value of the sort\'s parameter \\\n',
     f'                (true, true, Some(_)) if at_sort_parameter && !matches!(written_in, WrittenIn::Clause {{ of_a_block: true }}) && !{OUT}("FP") => "; a value of the sort\'s parameter \\\n'),
    ('kb/typing/rule_goal_routes.rs',
     '            let of_a_block = kb.is_block_rule(relation) || kb.written_check_copy_of(rid).is_some();\n',
     f'            let of_a_block = (kb.is_block_rule(relation) || kb.written_check_copy_of(rid).is_some()) && !{OUT}("BK");\n'),
    ('kb/typing/rules.rs',
     '    if let Some((spec, param)) = spec_as_type {\n',
     f'    if let Some((spec, param)) = spec_as_type.filter(|_| !{OUT}("QS")) {{\n'),
    ('kb/resolve.rs',
     '                let joins = self.type_variable_joins(&pin);\n',
     f'                if {OUT}("OV") && self.type_variable_joins(&pin).bindings.len() < pin.bindings.len() {{\n'
     f'                    panic!("OV: the type test is asked at a bound whose variable nothing fixed: `{{}}` of `{{}}`, pinned {{:?}}", crate::persistence::print::TermPrinter::new(self).print_value(bound.carried()), crate::persistence::print::TermPrinter::new(self).print_value(&value), pin.bindings.iter().map(|(v, t)| (v.name(), crate::persistence::print::TermPrinter::new(self).print_value(t))).map(|(n, t)| (self.local_name_of(n).to_string(), t)).collect::<Vec<_>>());\n'
     f'                }}\n'
     f'                let joins = if {OUT}("R1") {{ pin }} else {{ self.type_variable_joins(&pin) }};\n'),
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
