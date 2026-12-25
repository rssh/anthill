#!/usr/bin/env python3
"""Proposal 077 stage S4, the cache of provider layouts (docs/design/077-s4-plan.md, section 14):
writes the program for THE TIME OF A TEST OF A FUNCTION VALUE AGAINST A FUNCTION TYPE.

  function-values-gen.py N K > PROGRAM

N facts hold a function value each, and one rule tests each of them K times against
`(Int64) -> Int64`. The goal `checkF(?t)` then has N answers, with K tests of a function value
for each. With K = 1 it is the program of step 6 (../step6/run-time-function-values-gen.py). A
larger K makes the tests the larger part of the search, so that a difference of a part of a
microsecond a test shows in the time of the whole command.
"""
import sys

n, k = int(sys.argv[1]), int(sys.argv[2])
print("namespace s6t")
print("  import anthill.prelude.{Int64}")
print("  import anthill.reflect.{SortDomain}")
print()
print("  operation inc(x: Int64) -> Int64 = x + 1")
for i in range(n):
    print(f"  fact named({i}, inc)")
tests = ", ".join(["SortDomain[(Int64) -> Int64].check(?f)"] * k)
print(f"  rule checkF(?t) :- named(?t, ?f), {tests}")
print("end")
