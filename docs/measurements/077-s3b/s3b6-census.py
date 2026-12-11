#!/usr/bin/env python3
"""077 S3b step 6 — read the census the probe writes (`s3b6-census-probe.patch`, applied to the
tree, run with `ANTHILL_S3B6_LOG=<file>`): the places a type with no `SortDomain` meets a typed
column, a query's typed variable, an inferred column or a `SortDomain` requirement.

Each line is `kind  site  relation  slot  type  test`. A site is

  column               a written (or inferred, with a variable) typed column whose type has no
                       domain: it gets the waiting conformance check `domain(?x, T)` alone
  column-writtendomain a written domain's own clause (the generator, by design)
  query                a query's typed variable whose type has no domain
  inferred             an unwritten column whose inferred type has no variable and gets no check
  fetch                a written `SortDomain[T = X]` bracket refused: no provider answers it
  requires             a `requires SortDomain[T = X]` refused at a call, a construction or a
                       function value

A kind is the type's: `tuple`, `tuple-nodomain`, `fn` (a function type), `domain-<Kind>` (a type
with a domain; `-nofill` where a condition it reads has none), `data-declined` (a sort with
constructors whose domain was declined), `ownvalues` (an abstract sort with values of its own: an
interface type, an opaque sort), `opfree` (an abstract sort with no operation), `spec` (a sort
with a dictionary), `ctor-type` (a constructor written as a type), `var`, `other…`; `-applied`
where the type applies the sort to arguments.

    python3 -I docs/measurements/077-s3b/s3b6-census.py FILE [--site SITE] [--sites KIND]
"""
import collections
import sys


def main():
    args = sys.argv[1:]
    if not args:
        sys.exit(__doc__)
    path = args[0]
    only_site = None
    show = None
    rest = args[1:]
    while rest:
        flag = rest.pop(0)
        if flag == '--site':
            only_site = rest.pop(0)
        elif flag == '--sites':
            show = rest.pop(0)
        else:
            sys.exit(f"unknown flag {flag}")
    sites = collections.defaultdict(set)  # (kind, site, relation, slot, type) -> tests
    bad = 0
    for line in open(path, encoding='utf-8', errors='replace'):
        parts = line.rstrip('\n').split('\t')
        if len(parts) != 6:
            bad += 1
            continue
        kind, site, relation, slot, ty, test = parts
        if site == 'requires':
            # The renderer's line: `requires requires <op> - <dep> <test>`.
            kind = 'requires'
        if only_site and site != only_site:
            continue
        sites[(kind, site, relation, slot, ty)].add(test)
    by = collections.defaultdict(lambda: [0, 0, set()])
    for (kind, site, relation, _, _), tests in sites.items():
        row = by[(site, kind)]
        row[0] += 1
        row[1] += relation.startswith('anthill.')
        row[2] |= tests
    print(f"{'site':<22} {'kind':<34} {'sites':>6} {'stdlib':>7} {'tests':>6}")
    for (site, kind) in sorted(by):
        n, std, tests = by[(site, kind)]
        print(f"{site:<22} {kind:<34} {n:>6} {std:>7} {len(tests):>6}")
    if bad:
        print(f"\n{bad} line(s) not read (interleaved writes)")
    if show:
        print()
        for (kind, site, relation, slot, ty), tests in sorted(sites.items()):
            if kind == show:
                print(f"{site}\t{relation}\t{slot}\t{ty}\t{len(tests)}\t{sorted(tests)[0]}")


if __name__ == '__main__':
    main()
