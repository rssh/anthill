#!/usr/bin/env python3
"""Proposal 077 stage S4, step 6 as built (docs/design/077-s4-plan.md, section 13.6): THE TIME OF
A SEARCH BEFORE THE STEP AND WITH IT. Two builds of the CLI, both with anthill-core at opt-level
2, run in turn on the same queries.

  run-time.py ROUNDS BEFORE_BINARY AFTER_BINARY PROGRAM ANSWERS QUERY...

For each QUERY it runs `anthill query -p PROGRAM -i 's6t.*' --max-results N QUERY` with N = 1 and
with N = ANSWERS, and prints the whole command by the clock: least, quartile, median, in ms. The
run with one answer is the cost of the two loads and of starting the search; the difference
between the two runs is the search for the other answers.
"""
import collections, statistics, subprocess, sys, time

rounds, before, after, program, answers = int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
queries = sys.argv[6:]


def run(binary, query, n):
    start = time.perf_counter()
    out = subprocess.run(
        [binary, "query", "-p", program, "-i", "s6t.*", "--max-results", str(n), "--max-steps", "2000000000", query],
        capture_output=True, text=True)
    clock = (time.perf_counter() - start) * 1000.0
    lines = [l for l in out.stdout.splitlines() if l.strip()]
    return clock, len(lines), out.returncode


def stats(xs):
    xs = sorted(xs)
    return "%8.1f %8.1f %8.1f" % (xs[0], xs[len(xs) // 4], statistics.median(xs))


acc, shown = collections.defaultdict(list), {}
for _ in range(rounds):
    for query in queries:
        for n in (1, answers):
            for build, binary in (("before", before), ("after", after)):
                clock, lines, code = run(binary, query, n)
                acc[query, n, build].append(clock)
                shown[query, n, build] = (lines, code)
print(f"{rounds} runs of each, in turn; least, quartile, median (ms)")
for query in queries:
    print(f"\n{query}")
    print(f"  {'':34s} {'before the step':>26s}   {'with the step':>26s}   difference of the least")
    for n in (1, answers):
        b, a = acc[query, n, "before"], acc[query, n, "after"]
        lb, la = shown[query, n, "before"], shown[query, n, "after"]
        assert lb == la, f"the two builds print another number of lines, or end otherwise: {lb} and {la}"
        print(f"  {str(n) + ' answer(s), ' + str(la[0]) + ' lines printed':34s} {stats(b)}   {stats(a)}   {min(a) - min(b):+7.1f}")
    search_b = min(acc[query, answers, "before"]) - min(acc[query, 1, "before"])
    search_a = min(acc[query, answers, "after"]) - min(acc[query, 1, "after"])
    print(f"  {'the search for the other answers':34s} {search_b:26.1f}   {search_a:26.1f}   {search_a - search_b:+7.1f}  ({100.0 * (search_a - search_b) / search_b:+.1f} %)")
