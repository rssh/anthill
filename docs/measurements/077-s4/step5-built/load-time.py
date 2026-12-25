#!/usr/bin/env python3
"""Proposal 077 stage S4, step 5 as built (docs/design/077-s4-plan.md, section 11): THE TIME OF A
LOAD BEFORE THE STEP AND WITH IT. Two builds of the CLI, both with anthill-core at opt-level 2,
run in turn on the same programs.

  load-time.py ROUNDS BEFORE_BINARY AFTER_BINARY DIRECTORY PROGRAM...

DIRECTORY holds PROGRAM.anthill, written by ../step5-load-gen.py. For each program it prints the
whole command by the clock, and the phases of the two loads the command makes (the standard
library's, then the program's own; `ANTHILL_LOAD_TIMING=1`): least, quartile, median, in ms.
"""
import collections, os, re, statistics, subprocess, sys, time

rounds, before, after, directory = int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4]
programs = sys.argv[5:]
UNIT = {"ns": 1e-6, "µs": 1e-3, "ms": 1.0, "s": 1000.0}
KEYS = ["derive_sort_domains", "type_check_sorts", "ALL PHASES"]


def run(binary, program):
    env = dict(os.environ, ANTHILL_LOAD_TIMING="1")
    start = time.perf_counter()
    out = subprocess.run([binary, "load", f"{directory}/{program}.anthill"], capture_output=True, text=True, env=env)
    clock = (time.perf_counter() - start) * 1000.0
    loads, load = [collections.defaultdict(float), collections.defaultdict(float)], -1
    for line in (out.stdout + out.stderr).splitlines():
        m = re.match(r"\[load_timing\]\s+(.*): ([0-9.]+)(ns|µs|ms|s)$", line)
        if not m:
            continue
        name, val = re.sub(r" \(\d+ sorts\)", "", m.group(1)), float(m.group(2)) * UNIT[m.group(3)]
        if name == "scan_definitions":
            load += 1
        assert 0 <= load <= 1, "the command makes two loads"
        loads[load][name] += val
        loads[load]["ALL PHASES"] += val
    return clock, loads


def stats(xs):
    xs = sorted(xs)
    return "%7.1f %7.1f %7.1f" % (xs[0], xs[len(xs) // 4], statistics.median(xs))


acc = collections.defaultdict(list)
for _ in range(rounds):
    for program in programs:
        for build, binary in (("before", before), ("after", after)):
            clock, loads = run(binary, program)
            acc[program, build, "the whole command, by the clock"].append(clock)
            for which, phases in zip(("the library's load", "the program's load"), loads):
                for key in KEYS:
                    acc[program, build, f"{which}: {key}"].append(phases[key])
print(f"{rounds} runs of each, in turn; least, quartile, median (ms)")
for program in programs:
    print(f"\n{program}")
    print(f"  {'':46s} {'before the step':>23s}   {'with the step':>23s}   difference of the medians")
    rows = ["the whole command, by the clock"] + [f"{w}: {k}" for w in ("the library's load", "the program's load") for k in KEYS]
    for row in rows:
        b, a = acc[program, "before", row], acc[program, "after", row]
        print(f"  {row:46s} {stats(b)}   {stats(a)}   {statistics.median(a) - statistics.median(b):+6.1f}")
