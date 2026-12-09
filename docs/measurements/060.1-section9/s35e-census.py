#!/usr/bin/env python3
"""077 S3.5e census (s35e-runs.sh census): what is left of the reads of a type off a value.

usage: s35e-census.py HITS.log                  every tag: tests, files, and the tests' files
       s35e-census.py HITS.log PREFIX [PREFIX…]  the hits whose tag starts so, one per line

A hit is `tag \\t scope \\t test \\t detail`. A read is a tag `R0`–`R5`; an `OPEN-…` tag is what a
clause's citation passed when it opened, and reads nothing. A test is `module::name`, or
`main:<pid>:<argv>` for a spawned binary (a CLI run, a family's program)."""
import sys
from collections import defaultdict

def load(path):
    rows = []
    for line in open(path, encoding="utf-8", errors="replace"):
        p = line.rstrip("\n").split("\t")
        if len(p) >= 4:
            rows.append(p)
    return rows

def module(test):
    return test.split("::")[0] if "::" in test else test.split(":")[0]

def main():
    rows = load(sys.argv[1])
    if len(sys.argv) > 2:
        for p in rows:
            if any(p[0].startswith(pr) for pr in sys.argv[2:]):
                print("\t".join(p))
        return
    by_tag = defaultdict(set)
    for p in rows:
        by_tag[p[0]].add(p[2])
    print(f"{'tag':60} {'tests':>6} {'files':>6}")
    for tag in sorted(by_tag):
        ts = by_tag[tag]
        print(f"{tag:60} {len(ts):6} {len({module(t) for t in ts}):6}")
    reads = set().union(*[ts for tag, ts in by_tag.items() if tag.startswith("R")] or [set()])
    print(f"\ntests with a read: {len(reads)}, in {len({module(t) for t in reads})} files")
    per_file = defaultdict(set)
    for t in reads:
        per_file[module(t)].add(t)
    for f, ts in sorted(per_file.items(), key=lambda kv: -len(kv[1])):
        print(f"  {f:60} {len(ts):4}")

if __name__ == "__main__":
    main()
