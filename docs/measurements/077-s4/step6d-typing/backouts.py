#!/usr/bin/env python3
"""Proposal 077 stage S4, the two fixes of step 6d of stage S3b that are typing at load
(docs/design/077-s4-plan.md, section 15; RESUME.md in this folder): THE BACK-OUTS.

An axis is a temporary mutation of the source. For each axis the script applies the mutation,
runs the tests of the two fixes, the tests that name a type constructor or a higher-kinded
parameter, and the tests of the domains, in an optimized build with debug assertions, records
which tests fail, and puts the source back.

  docs/measurements/077-s4/step6d-typing/backouts.py [AXIS ...]   # no argument: the control, then every axis

It writes rustland/target/077-s4-step6d-backouts/<axis>.log and prints, for each axis, how many
tests passed and failed and the names of the failed ones. What it printed is kept beside it, in
backouts.txt.
"""
import hashlib
import io
import os
import re
import subprocess
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", ".."))
KB = os.path.join(ROOT, "rustland", "anthill-core", "src", "kb")
LOAD = os.path.join(KB, "load.rs")
RULES = os.path.join(KB, "typing", "rules.rs")
CTOR = os.path.join(KB, "typing", "type_ctor.rs")
OUT = os.path.join(ROOT, "rustland", "target", "077-s4-step6d-backouts")

# One mutation: the file, the text as written, the text it is replaced by. The text as written
# must stand in the file exactly once.
MUTATIONS = {
    # [S] fix 1 off at a rule head: `expand_rule_head_bound_type_params` keeps every bound as it
    # is written. The reduction still runs, and its answer is dropped.
    "S": (
        LOAD,
        "            match super::typing::written_bound_reduced(kb, as_term, owner, sp) {\n",
        "            match super::typing::written_bound_reduced(kb, as_term, owner, sp).map(|_| None::<TermId>) {\n",
    ),
    # [Q] fix 1 off at a query's typed variable: `typed_query_variable_goals` keeps the bound as
    # it is written.
    "Q": (
        RULES,
        "    let bound = match written_bound_reduced(kb, bound, owner, span) {\n",
        "    let bound = match written_bound_reduced(kb, bound, owner, span).map(|_| None::<TermId>) {\n",
    ),
    # [H] fix 2 off: `expand_unwritten_type_params_named` expands a constructor written bare at a
    # higher-kinded parameter, as it did.
    "H": (
        LOAD,
        "                } else if constructor_written_bare_at(kb, functor, k, c) {\n",
        "                } else if false && constructor_written_bare_at(kb, functor, k, c) {\n",
    ),
    # [P] the stop of the reduction's passes as it was before the review of 2026-12-25:
    # `written_type_reduced` also stops where a pass leaves the kinds of constructor that it
    # found, though the pass reduced something.
    "P": (
        CTOR,
        "        if !progressed {\n"
        "            break;\n"
        "        }\n"
        "        flags = return_reducible_ctors(kb, reduced.as_ref().unwrap_or(ty));\n",
        "        let next = return_reducible_ctors(kb, reduced.as_ref().unwrap_or(ty));\n"
        "        if !progressed || next == flags {\n"
        "            break;\n"
        "        }\n"
        "        flags = next;\n",
    ),
}

AXES = ["control", "S", "Q", "H", "P"]

FILTERS = [
    # the two fixes, and every other test of the ticket
    "wi_v69ps_",
    # the tests that name `Concat[` or `Without[`
    "wi1130_", "wi714_", "wi727_", "wi728_", "wi732_", "wi734_", "wi_5r2xt", "wi_yqb1y",
    # the tests that name a higher-kinded parameter
    "wi383_", "wi431_", "wi451_", "wi452_", "wi453_", "wi454_", "wi_50zmn", "wi_64272",
    "wi_7k84m", "wi_c6gk8", "wi_cbrd2", "wi_dk83q", "wi_gjw9z", "wi_h31pj", "wi_qv5w5",
    "wi_shed7", "wi_skwth",
    # the tests of the domains
    "wi743", "wi_5tk6b", "wi_dapcn_s35d", "wi_yr3n7", "wi_yfd7f", "wi_rah0z", "wi_09e6m",
    "wi_80zv8", "wi_hwd8a", "wi_4zrtg",
]

ANSI = re.compile(r"\x1b\[[0-9;]*[A-Za-z]|\x1b\(B")


def read(path):
    return io.open(path, encoding="utf-8").read()


def write(path, text):
    io.open(path, "w", encoding="utf-8").write(text)


def run_axis(axis, originals):
    texts = dict(originals)
    if axis != "control":
        for name in axis.split("+"):
            path, old, new = MUTATIONS[name]
            count = texts[path].count(old)
            assert count == 1, (axis, name, "the text as written stands", count, "times")
            texts[path] = texts[path].replace(old, new)
    try:
        for path, text in texts.items():
            if text != originals[path]:
                write(path, text)
        env = dict(os.environ, ANTHILL_TEST_OPT="2")
        cmd = ["scripts/test.sh", "-p", "anthill-core", "--test", "wi_tests", "--"] + FILTERS
        done = subprocess.run(
            cmd, cwd=os.path.join(ROOT, "rustland"), env=env,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=5400,
        )
        log = ANSI.sub("", done.stdout.decode("utf-8", "replace")).replace("\r", "")
    finally:
        for path, text in originals.items():
            write(path, text)
    write(os.path.join(OUT, axis.replace("+", "_") + ".log"), log)
    lines = [re.sub(r"^\[ *\d+s\] ", "", line) for line in log.split("\n")]
    passed = failed = 0
    for line in lines:
        m = re.match(r"test result: \w+\. (\d+) passed; (\d+) failed", line)
        if m:
            passed += int(m.group(1))
            failed += int(m.group(2))
    names = sorted({m.group(1) for line in lines for m in [re.match(r"test (\S+) \.\.\. FAILED", line)] if m})
    built = not any(line.startswith("error: could not compile") for line in lines)
    print(f"[{axis}] exit {done.returncode}, built: {built}, {passed} passed, {failed} failed", flush=True)
    for name in names[:30]:
        print(f"    FAILED {name}", flush=True)
    if len(names) > 30:
        print(f"    ... and {len(names) - 30} more", flush=True)


def main():
    axes = sys.argv[1:] or AXES
    os.makedirs(OUT, exist_ok=True)
    originals = {LOAD: read(LOAD), RULES: read(RULES), CTOR: read(CTOR)}
    before = {p: hashlib.sha256(t.encode()).hexdigest() for p, t in originals.items()}
    for axis in axes:
        run_axis(axis, originals)
    after = {p: hashlib.sha256(read(p).encode()).hexdigest() for p in originals}
    assert before == after, "the source was not put back"
    print("the source is as it was", flush=True)


if __name__ == "__main__":
    main()
