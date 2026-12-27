#!/usr/bin/env python3
"""WI-20261127-V69PS, the three refusals at load of docs/design/077-s4-plan.md, section 17:
THE BACK-OUTS.

An axis is a temporary mutation of the source. For each axis the script applies the mutation,
runs the tests of the ticket and the tests of the domains, in an optimized build with debug
assertions, records which tests fail, and puts the source back.

  docs/measurements/077-s4/open-cases/backouts.py [AXIS ...]   # no argument: the control, then every axis

It writes rustland/target/077-s4-open-cases-backouts/<axis>.log and prints, for each axis, how
many tests passed and failed and the names of the failed ones. What it printed is kept beside it,
in backouts.txt.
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
OUT = os.path.join(ROOT, "rustland", "target", "077-s4-open-cases-backouts")

# One mutation: the file, the text as written, the text it is replaced by. The text as written
# must stand in the file exactly once.
MUTATIONS = {
    # [N] case 1 off: `Loader::admit_block_rule` refuses no block for the last name of its spec.
    "N": (
        LOAD,
        "        if let (Some(spec), Some(last)) = (block_spec, spec_name.and_then(|n| n.segments.last())) {\n",
        "        if let (Some(spec), Some(last), true) = (block_spec, spec_name.and_then(|n| n.segments.last()), false) {\n",
    ),
    # [R] case 2 off: `derive_sort_domains` drops what `refuse_written_domains_not_read` finds.
    "R": (
        LOAD,
        "    errors.extend(refuse_written_domains_not_read(kb, &reached));\n",
        "    let _ = refuse_written_domains_not_read(kb, &reached);\n",
    ),
    # [K] case 2, one half off: a sort with no constructors that is given no domain counts as one
    # whose job the first pass read.
    "K": (
        LOAD,
        "        let primitive = is_prelude_sort_qn(kb.qualified_name_of(kb.canonical_sort_sym(job.sort)));\n",
        "        let primitive = is_prelude_sort_qn(kb.qualified_name_of(kb.canonical_sort_sym(job.sort)));\n"
        "        reached.insert(kb.canonical_sort_sym(job.sort));\n",
    ),
    # [H] case 2 asked of a sort that HAS a domain too: a later load's clause for a sort of an
    # earlier load.
    "H": (
        LOAD,
        "            || kb.has_sort_domain(sort)\n"
        "            || !said.insert(sort)\n",
        "            || !said.insert(sort)\n",
    ),
    # [Q] case 3 off: `derive_sort_domains` refuses no named requirement of `SortDomain`.
    "Q": (
        LOAD,
        "            if let Some(binder) = named_sort_domain_requirement(kb, job.sort) {\n",
        "            if let Some(binder) = named_sort_domain_requirement(kb, job.sort).filter(|_| false) {\n",
    ),
}

AXES = ["control", "N", "R", "K", "H", "Q"]

FILTERS = [
    # the three refusals, and every other test of the ticket
    "wi_v69ps_",
    # the tests of the domains
    "wi743", "wi_5tk6b", "wi_dapcn_s35d", "wi_yr3n7", "wi_yfd7f", "wi_rah0z", "wi_shed7",
    "wi_09e6m", "wi_80zv8", "wi_hwd8a", "wi_4zrtg", "wi_szkv7",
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
    originals = {LOAD: read(LOAD)}
    before = {p: hashlib.sha256(t.encode()).hexdigest() for p, t in originals.items()}
    for axis in axes:
        run_axis(axis, originals)
    after = {p: hashlib.sha256(read(p).encode()).hexdigest() for p in originals}
    assert before == after, "the source was not put back"
    print("the source is as it was", flush=True)


if __name__ == "__main__":
    main()
