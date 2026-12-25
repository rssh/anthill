#!/usr/bin/env python3
"""Proposal 077 stage S4, the cache of provider layouts (docs/design/077-s4-plan.md, section 14):
THE BACK-OUTS.

An axis is a temporary mutation of the source. For each axis the script applies the mutation,
runs the tests of the cache and the tests of the domains in an optimized build with debug
assertions, records which tests fail, and puts the source back.

  docs/measurements/077-s4/cache/backouts.py [AXIS ...]   # no argument: the control, then every axis

It writes rustland/target/077-s4-cache-backouts/<axis>.log and prints, for each axis, how many
tests passed and failed and the names of the failed ones.
"""
import hashlib
import io
import os
import re
import subprocess
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", ".."))
KB = os.path.join(ROOT, "rustland", "anthill-core", "src", "kb")
FILL = os.path.join(KB, "fill_derive.rs")
MOD = os.path.join(KB, "mod.rs")
COPY = os.path.join(KB, "deep_clone.rs")
OUT = os.path.join(ROOT, "rustland", "target", "077-s4-cache-backouts")

# One mutation: the file, the text as written, the text it is replaced by. The text as written
# must stand in the file exactly once.
MUTATIONS = {
    # [K] `fill_derive::domain_layout` never reads a kept row.
    "K": (
        FILL,
        "    let kept = kb.domain_layout_cache.borrow_mut().kept(NamesRead::of(kb), sort);\n",
        "    let kept: Option<DomainLayout> = None;\n",
    ),
    # [F] `KnowledgeBase::invalidate_requires_chain_cache` does not forget the rows.
    "F": (
        MOD,
        "        self.domain_layout_cache.borrow_mut().forget();\n",
        "",
    ),
    # [S] `DomainLayoutCache::read_under` compares nothing: a row is read under any counts.
    "S": (
        FILL,
        "        if self.names != names {\n            self.rows.clear();",
        "        if false && self.names != names {\n            self.rows.clear();",
    ),
    # [P] `KnowledgeBase::deep_clone` copies the kept rows.
    "P": (
        COPY,
        "            domain_layout_cache: RefCell::new(Default::default()),\n",
        "            domain_layout_cache: plain(&self.domain_layout_cache),\n",
    ),
    # [C] no use of a kept row is compared with its computation.
    "C": (
        FILL,
        "            Some(&kept),\n            compute_domain_layout(kb, sort).as_ref(),\n",
        "            Some(&kept),\n            Some(&kept),\n",
    ),
}

AXES = ["control", "K", "F", "S", "F+S", "P", "C", "F+C", "F+S+C"]

FILTERS = [
    "layout_cache_tests",
    "wi_v69ps_", "wi743", "wi_5tk6b", "wi_dapcn_s35d", "wi_yr3n7", "wi_yfd7f", "wi_rah0z",
    "wi_shed7", "wi_09e6m", "wi_80zv8", "wi_hwd8a", "wi_4zrtg",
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
        cmd = ["scripts/test.sh", "-p", "anthill-core", "--lib", "--test", "wi_tests", "--"] + FILTERS
        done = subprocess.run(
            cmd, cwd=os.path.join(ROOT, "rustland"), env=env,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=3600,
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
    for name in names[:14]:
        print(f"    FAILED {name}", flush=True)
    if len(names) > 14:
        print(f"    ... and {len(names) - 14} more", flush=True)


def main():
    axes = sys.argv[1:] or AXES
    os.makedirs(OUT, exist_ok=True)
    originals = {FILL: read(FILL), MOD: read(MOD), COPY: read(COPY)}
    before = {p: hashlib.sha256(t.encode()).hexdigest() for p, t in originals.items()}
    for axis in axes:
        run_axis(axis, originals)
    after = {p: hashlib.sha256(read(p).encode()).hexdigest() for p in originals}
    assert before == after, "the source was not put back"
    print("the source is as it was", flush=True)


if __name__ == "__main__":
    main()
