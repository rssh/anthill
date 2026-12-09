#!/usr/bin/env python3
"""077 S3.5d, item 5 (proposal 077 question 9; WI-20261127-DAPCN) — the back-out switches of "a sort
with no constructors has a domain". The record is docs/design/077-s3-domains-by-head-and-typed-facts.md,
"S3.5d — built", item 5; the rows each switch fails are written at the head of
rustland/anthill-core/tests/include/wi_dapcn_s35d_sort_with_no_constructors_test.rs.

    python3 -I docs/measurements/060.1-section9/s35d-base-backouts.py N|C|L|K|P   # apply one switch
    python3 -I docs/measurements/060.1-section9/s35d-base-backouts.py restore     # take every switch out
    python3 -I docs/measurements/060.1-section9/s35d-base-backouts.py check       # fail if one is in

Each switch is a list of (file, text, switched text) edits, applied only where the text occurs
exactly once. `s35d-base-backouts.sh` runs `wi_tests` under each, and restores first and after.

  N  no domain job for a sort with no constructors (`load::exit_sort_with_body`'s branch).
  C  every class of such a sort given the outer-type test: no decline, no class assert, no
     later-load refusal (`fill_derive::why_no_outer_type_test` answering `None`).
  L  the later-load refusal answering nothing (`refuse_outer_type_tests_given_an_operation`).
  K  the later-load refusal's first form: any change of the sort's class.
  P  a sort with values of its own by a provision at itself alone declined again.
"""
import pathlib
import sys

R = pathlib.Path(__file__).resolve().parents[3] / 'rustland' / 'anthill-core' / 'src' / 'kb'
F = R / 'fill_derive.rs'
REFUSAL = "        .filter_map(|s| {\n            let why = why_no_outer_type_test(kb, s)?;\n"
SWITCHES = {
    'N': [(R / 'load.rs',
           "        } else if param_refs.is_empty()\n            && !s.is_type_param\n",
           "        } else if false && param_refs.is_empty()\n            && !s.is_type_param\n")],
    'C': [(F,
           "fn why_no_outer_type_test(kb: &KnowledgeBase, sort: Symbol) -> Option<&'static str> {\n"
           "    use crate::kb::typing::SortClass;\n",
           "fn why_no_outer_type_test(kb: &KnowledgeBase, sort: Symbol) -> Option<&'static str> {\n"
           "    if true { return None; }\n"
           "    use crate::kb::typing::SortClass;\n")],
    'L': [(F, REFUSAL,
           "        .filter_map(|s| {\n            let why = why_no_outer_type_test(kb, s).filter(|_| false)?;\n")],
    'K': [(F, REFUSAL,
           "        .filter_map(|s| {\n"
           "            let why = (crate::kb::typing::sort_class(kb, s) != crate::kb::typing::SortClass::OperationFree)\n"
           "                .then_some(\"its class changed\")?;\n")],
    'P': [(F,
           "        SortClass::OwnValues if crate::kb::typing::own_values_by_a_provision_alone(kb, sort) => None,\n",
           "        SortClass::OwnValues if false && crate::kb::typing::own_values_by_a_provision_alone(kb, sort) => None,\n")],
}


def apply(key):
    for path, text, switched in SWITCHES[key]:
        s = path.read_text()
        assert s.count(text) == 1, (key, path.name, s.count(text))
        path.write_text(s.replace(text, switched))


def restore():
    for key, edits in SWITCHES.items():
        for path, text, switched in edits:
            s = path.read_text()
            if s.count(switched) == 1:
                path.write_text(s.replace(switched, text))
                print('restored', key)


def check():
    left = [key for key, edits in SWITCHES.items()
            for path, _, switched in edits if switched in path.read_text()]
    if left:
        sys.exit(f'switches left in the sources: {left}')
    for key, edits in SWITCHES.items():
        for path, text, _ in edits:
            assert path.read_text().count(text) == 1, (key, path.name, 'the switched text moved')
    print('no switch in the sources')


if __name__ == '__main__':
    arg = sys.argv[1] if len(sys.argv) > 1 else ''
    if arg == 'restore':
        restore()
    elif arg == 'check':
        check()
    elif arg in SWITCHES:
        apply(arg)
        print('applied', arg)
    else:
        sys.exit(__doc__)
