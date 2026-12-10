#!/usr/bin/env python3
"""077 S3b census (s3b-runs.sh census): what a typed column's citation passes, and what runs.

usage: s3b-census.py HITS.log                    the tables
       s3b-census.py HITS.log OUTCOME [OUTCOME…]  the CITE hits whose outcome starts so, one per line

A CITE hit is `CITE \\t scope \\t who \\t outcome \\t at`: a citation of a typed column at load
(`trusted`, or `plain:<why>`), a typed column given no fill (`nofill:<why>`), or a refusal of the
deep check at run time (scope `run`). A COUNT hit is `COUNT \\t tag \\t who \\t n`, what one thread
ran. `who` is a test (`module::name`), or `main:<pid>:<argv>` / `unnamed:<pid>:<argv>` for a
spawned binary or a thread a test spawned."""
import sys
from collections import defaultdict


def load(path):
    cites, counts = [], []
    for line in open(path, encoding="utf-8", errors="replace"):
        p = line.rstrip("\n").split("\t")
        if p[0] == "CITE" and len(p) >= 5:
            cites.append(p[1:5])
        elif p[0] == "COUNT" and len(p) >= 4:
            counts.append((p[1], p[2], int(p[3])))
    return cites, counts


def main():
    cites, counts = load(sys.argv[1])
    if len(sys.argv) > 2:
        for scope, who, outcome, at in cites:
            if any(outcome.startswith(o) for o in sys.argv[2:]):
                print("\t".join((scope, outcome, at, who)))
        return
    # Citations: by scope and outcome, the distinct sites and the tests that loaded one.
    sites = defaultdict(set)
    tests = defaultdict(set)
    for scope, who, outcome, at in cites:
        key = (scope, outcome)
        sites[key].add(at)
        tests[key].add(who)
    print("CITATIONS AND COLUMNS WITH NO FILL (distinct sites / tests that met one)")
    for key in sorted(sites, key=lambda k: (k[0], -len(sites[k]))):
        print(f"  {key[0]:7} {key[1]:40} {len(sites[key]):6} {len(tests[key]):6}")
    # Run time: each tag summed over threads, and how many threads ran it.
    total = defaultdict(int)
    threads = defaultdict(int)
    for tag, who, n in counts:
        total[tag] += n
        threads[tag] += 1
    print("RUN TIME (total / threads that ran it)")
    for tag in sorted(total):
        print(f"  {tag:24} {total[tag]:12} {threads[tag]:7}")


if __name__ == "__main__":
    main()
