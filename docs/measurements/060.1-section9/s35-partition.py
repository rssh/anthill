#!/usr/bin/env python3
"""077 S3.5 census (s35-runs.sh census): each test in one class, the first that holds in the
order below, and the plain count of each class. usage: s35-partition.py HITS.log [HITS.log …]"""
import sys
from collections import defaultdict, OrderedDict
tags = defaultdict(set)   # test -> tags
for path in sys.argv[1:]:
    for line in open(path, encoding="utf-8", errors="replace"):
        p = line.rstrip("\n").split("\t")
        if len(p) < 4:
            continue
        tags[p[2]].add(p[0])
def has(t, *prefixes):
    return any(any(x.startswith(pr) for pr in prefixes) for x in tags[t])
classes = OrderedDict([
    ("nothing passed (S3.3 kinds 1-7)", lambda t: has(t, "OPEN-column-unrouted", "R0-", "R1-guard-pin:param-unpassed", "R2-conform-pin-unrouted:param-unpassed", "OPEN-conform-open-bare")),
    ("guard carrier pinned (Q1)", lambda t: has(t, "R1-domain-pin:guard")),
    ("simp guard at run time (Q2)", lambda t: has(t, "R4-simp-guard-pin-run", "R4b-simp-guard-dict-run")),
    ("passed, the value disagrees", lambda t: has(t, "R1-guard-pin:param-disagree")),
    ("passed, a wildcard part", lambda t: has(t, "R1-guard-pin:param-partial", "R2-conform-pin-unrouted:param-partial")),
    ("a domain goal at an unnamed variable", lambda t: has(t, "R1-domain-pin:noread")),
    ("a derived fill's condition", lambda t: has(t, "R3-")),
    ("an operation's requirement (073's)", lambda t: has(t, "R5c-")),
    ("passed a non-dictionary", lambda t: has(t, "R2-conform-pin-unrouted:param-nondict")),
    ("a variable bound to a variable", lambda t: has(t, "R2-conform-pin-routed:noread", "R2-conform-pin-unrouted:noread")),
    ("passed and agrees", lambda t: has(t, "R1-guard-pin:param-agree", "R2-conform-pin-routed:param-agree", "R2-conform-pin-unrouted:param-agree")),
    ("value open (nothing read)", lambda t: any("valueopen" in x for x in tags[t])),
    ("simp guard at load (static types)", lambda t: has(t, "R4-simp-guard-pin-load", "R4b-simp-guard-dict-load")),
])
first = defaultdict(set); plain = defaultdict(set)
for t in tags:
    hit = None
    for name, f in classes.items():
        if f(t):
            plain[name].add(t)
            if hit is None:
                hit = name
    if hit:
        first[hit].add(t)
def files(ts):
    return len({x.split("::")[0] for x in ts})
print(f"{'class':45} {'first':>6} {'files':>6} {'plain':>6}")
for name in classes:
    print(f"{name:45} {len(first[name]):6} {files(first[name]):6} {len(plain[name]):6}")
reads = set().union(*[first[n] for n in classes])
print("tests with a read:", len(reads), "files", files(reads))
