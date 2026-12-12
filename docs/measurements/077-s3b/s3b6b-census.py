#!/usr/bin/env python3
"""077 S3b step 6b (WI-20261127-V69PS) — read the census `s3b6b-runs.sh` writes under prototype B.

Each line is `kind \t site \t type \t test`, one per place a type that is its own domain (a function
type, a marker applied) gives a domain:

  column             a typed column the clause writes, now with its `check` and `fill`
  column-check-only  an unwritten column the clause's typing types (step 5), now checked
  field              a sort with constructors whose field is at such a type, now derived
  route              a dictionary built at load where the type is a part (a column's own, a citation's)
  bracket            a written `SortDomain[T = X]` member goal, now dispatched through the type

A site counts once, whatever number of tests met it.

    python3 -I s3b6b-census.py OUT/B.census
"""
import collections
import sys


def main(path):
    sites = collections.defaultdict(set)
    for line in open(path, encoding="utf-8"):
        parts = line.rstrip("\n").split("\t")
        if len(parts) != 4:
            continue
        kind, site, ty, test = parts
        sites[(kind, site, ty)].add(test)
    by_kind = collections.defaultdict(list)
    for (kind, site, ty), tests in sites.items():
        by_kind[kind].append((site, ty, tests))
    for kind in sorted(by_kind):
        rows = sorted(by_kind[kind])
        stdlib = [r for r in rows if r[0].startswith("anthill.")]
        print(f"== {kind}: {len(rows)} sites ({len(stdlib)} in the stdlib), "
              f"{len(set().union(*(r[2] for r in rows)))} tests")
        heads = collections.Counter("arrow" if "->" in ty or ty.startswith("Function") else "marker"
                                    for _, ty, _ in rows)
        print("   by type: " + ", ".join(f"{k} {v}" for k, v in sorted(heads.items())))
        for site, ty, tests in rows:
            sample = sorted(tests)[0]
            print(f"   {site}\t{ty}\t{len(tests)} test(s), e.g. {sample}")


if __name__ == "__main__":
    main(sys.argv[1])
