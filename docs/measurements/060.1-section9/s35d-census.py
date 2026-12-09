#!/usr/bin/env python3
"""077 S3.5d census (WI-20261127-DAPCN): the probe's hits and the rows its refusal moves.

    python3 -I docs/measurements/060.1-section9/s35d-census.py OUT/refuse.log OUT/refuse.out

OUT/refuse.log is the probe's log (`tag \t who \t detail`), OUT/refuse.out `scripts/test.sh`'s
output of the run in `refuse` mode, both written by `s35d-runs.sh OUT refuse`. HEAD's gate passes
every row, so a row that fails in `refuse` mode is a row the refusal moves. The record is
docs/design/077-s3-domains-by-head-and-typed-facts.md, "S3.5d — measured", which sorts the moved
rule-goal rows further by reading each row's failure and fixture.
"""
import collections
import re
import sys

hits_path, gate_path = sys.argv[1], sys.argv[2]

# --- the hits -------------------------------------------------------------------------------
hits = []  # (tag, who, detail)
for line in open(hits_path, encoding="utf-8", errors="replace"):
    parts = line.rstrip("\n").split("\t", 2)
    if len(parts) == 3:
        hits.append(tuple(parts))


def klass(tag, detail):
    """The class a hit is counted in: its tag, with what it names."""
    if tag == "op-rigid":
        whose = re.search(r"whose=(\S+)", detail).group(1)
        inop = re.search(r"in_op=(\S+)", detail).group(1)
        return f"op-rigid:{whose}" + ("" if inop == "true" else ":rulegoal")
    if tag == "goal-caller":
        c = re.search(r"class=(\S+)", detail).group(1)
        shape = re.search(r"shape=(\S+)", detail).group(1)
        return f"goal-caller:{c}:{shape}"
    return tag


REFUSED = lambda k: k.startswith("op-rigid:own") or k.startswith("op-rigid:sort") or (
    k.startswith("op-rigid:unlisted")) or k.startswith("goal-caller:")

by_class_tests = collections.defaultdict(set)
by_class_sites = collections.defaultdict(set)
tests_classes = collections.defaultdict(set)
for tag, who, detail in hits:
    k = klass(tag, detail)
    by_class_tests[k].add(who)
    site = re.sub(r"\bp=\d+\b", "", detail)
    by_class_sites[k].add((who.split("::")[0], site))
    tests_classes[who].add(k)


def file_of(test):
    return test.split("::")[0] if "::" in test else test


print("== hits by class: tests (files) [distinct sites] ==")
for k in sorted(by_class_tests, key=lambda k: -len(by_class_tests[k])):
    tests = by_class_tests[k]
    files = {file_of(t) for t in tests}
    mark = " REFUSED" if REFUSED(k) else ""
    print(f"  {k:45s} {len(tests):5d} ({len(files):3d}) [{len(by_class_sites[k]):4d}]{mark}")

# --- the failed rows ------------------------------------------------------------------------
ansi = re.compile(r"\x1b\[[0-9;]*m|\x1b\(B")
failed = []
for line in open(gate_path, encoding="utf-8", errors="replace"):
    line = ansi.sub("", line)
    m = re.match(r"^\[\s*\d+s\]\s+test (\S+) \.\.\. FAILED", line)
    if m:
        failed.append(m.group(1))
failed = sorted(set(failed))
print(f"\n== rows failed in refuse mode: {len(failed)} ==")

moved = collections.defaultdict(list)
for t in failed:
    ks = sorted(k for k in tests_classes.get(t, ()) if REFUSED(k))
    key = ",".join(ks) if ks else "NO REFUSED HIT (spawned binary, or not the probe's)"
    moved[key].append(t)
for key in sorted(moved, key=lambda k: -len(moved[k])):
    rows = moved[key]
    files = collections.Counter(file_of(t) for t in rows)
    print(f"\n  {key}: {len(rows)} rows, {len(files)} files")
    for f, n in files.most_common():
        print(f"      {n:3d}  {f}")

print("\n== failed rows, each with its classes ==")
for t in failed:
    print(f"  {t}\t{','.join(sorted(tests_classes.get(t, ())))}")
