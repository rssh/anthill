#!/usr/bin/env python3
"""077 S3.5 census: the tests that left and entered "nothing passed" between two runs' hits.
usage: s35-moved.py OLD.log NEW.log"""
import sys
from collections import defaultdict
def nothing_passed(path):
    tags = defaultdict(set)
    for line in open(path, encoding="utf-8", errors="replace"):
        p = line.rstrip("\n").split("\t")
        if len(p) < 4 or p[0] == "route": continue
        tags[p[2]].add(p[0])
    pre = ("OPEN-column-unrouted", "R0-", "R1-guard-pin:param-unpassed", "R2-conform-pin-unrouted:param-unpassed", "OPEN-conform-open-bare")
    return {t for t, ts in tags.items() if any(x.startswith(pre) for x in ts)}, tags
a, at = nothing_passed(sys.argv[1]); b, bt = nothing_passed(sys.argv[2])
print("left nothing-passed:", len(a - b)); [print("  -", t) for t in sorted(a - b)]
print("entered nothing-passed:", len(b - a)); [print("  +", t, sorted(bt[t])) for t in sorted(b - a)]
