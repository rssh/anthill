#!/usr/bin/env python3
"""077 S3.5b census: the routes goals' typed columns were given, by how (`stamped` by the goal's
column types, `unstamped` by its arguments' shapes, `open`) and what (`concrete`, `declared`,
`none`); with KIND,CLASS, that route's tests by file. usage: s35-routes.py HITS.log [KIND,CLASS]"""
import sys
from collections import defaultdict
hits = defaultdict(int); tests = defaultdict(set)
for line in open(sys.argv[1], encoding="utf-8", errors="replace"):
    p = line.rstrip("\n").split("\t")
    if len(p) < 5 or p[0] != "route": continue
    key = (p[3], p[4])
    hits[key] += 1; tests[key].add(p[2])
for key in sorted(hits):
    print(f"{key[0]:10} {key[1]:9} hits {hits[key]:5} tests {len(tests[key]):4} files {len({t.split('::')[0] for t in tests[key]}):3}")
if len(sys.argv) > 2:
    want = tuple(sys.argv[2].split(","))
    files = defaultdict(int)
    for t in tests[want]: files[t.split("::")[0]] += 1
    for f, n in sorted(files.items(), key=lambda x: -x[1]): print(f"  {n:3} {f}")
