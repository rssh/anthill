#!/usr/bin/env python3
"""Proposal 077 stage S4, step 6 as built (docs/design/077-s4-plan.md, section 13.6): writes the
program for THE TIME OF A TEST OF A FUNCTION VALUE AGAINST A FUNCTION TYPE.

  run-time-function-values-gen.py N > PROGRAM

N facts hold a function value each, and one rule tests each of them against `(Int64) -> Int64`.
The goal `checkF(?t)` then has N answers, one test of a function value for each. It is the one
kind of goal that computes a provider's layout while the search runs (layout-calls.txt).
"""
import sys

n = int(sys.argv[1])
print("namespace s6t")
print("  import anthill.prelude.{Int64}")
print("  import anthill.reflect.{SortDomain}")
print()
print("  operation inc(x: Int64) -> Int64 = x + 1")
for k in range(n):
    print(f"  fact named({k}, inc)")
print("  rule checkF(?t) :- named(?t, ?f), SortDomain[(Int64) -> Int64].check(?f)")
print("end")
