#!/usr/bin/env python3
"""077 S3b step 5 — read the census `s3b5-runs.sh` writes (`OUT/MODE.census`).

Each line is an inferred concrete column the rule sweep met: its kind, the clause's relation,
the column's slot, its type and the thread (the test) whose load met it. A kind is

  data-Some(Derived)   a data sort's type whose domain is derived from its constructors
  data-Some(Written)   a data sort's type whose domain is written (a `SortDomain` block's fill)
  data-nofill          a data sort's type with no domain for a condition it reads
  data-noroute         a data sort's type whose dictionary does not build at load
  prim-…               a primitive's type (`Int64`, `String`, `Bool`, …)
  nodomain             a sort's type with no domain (`Symbol`, a spec, an abstract sort)
  tuple, other         a tuple; a type that names no sort (a function type)

Only the two `data-Some(…)` kinds get the prototype's check-only bound.

    python3 -I docs/measurements/077-s3b/s3b5-census.py OUT/off.census [--sites KIND]
"""
import collections
import sys


def main():
    args = sys.argv[1:]
    if not args:
        sys.exit(__doc__)
    path = args[0]
    show = args[2] if len(args) > 2 and args[1] == '--sites' else None
    sites = collections.defaultdict(set)  # (kind, relation, slot, type) -> tests
    for line in open(path, encoding='utf-8'):
        parts = line.rstrip('\n').split('\t')
        if len(parts) != 5:
            continue
        kind, relation, slot, ty, test = parts
        sites[(kind, relation, slot, ty)].add(test)
    by_kind = collections.defaultdict(lambda: [0, 0, set()])
    for (kind, relation, _, _), tests in sites.items():
        row = by_kind[kind]
        row[0] += 1
        row[1] += relation.startswith('anthill.')
        row[2] |= tests
    print(f"{'kind':<22} {'sites':>6} {'stdlib':>7} {'tests':>6}")
    for kind in sorted(by_kind):
        n, std, tests = by_kind[kind]
        print(f"{kind:<22} {n:>6} {std:>7} {len(tests):>6}")
    if show:
        print()
        for (kind, relation, slot, ty), tests in sorted(sites.items()):
            if kind == show:
                print(f"{relation}\t{slot}\t{ty}\t{len(tests)}")


if __name__ == '__main__':
    main()
