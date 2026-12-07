#!/usr/bin/env python3
"""077 S3.5c (060.1 §8.24 (i), 077 question 2 (a), WI-20261127-DAPCN) — the census of the
S3.5c probe's log: who hands the resolver goals no typing reached, what typing them as a written
query refuses or routes, what it costs, and who hands `kb.simplify` a term.

    python3 -I docs/measurements/060.1-section9/s35c-census.py LOG [--examples N]

Run it from the repository root: a caller in a test helper is named by reading its file there.
A log line is `door caller who goals outcome type_us run_us`, tab-separated
(`anthill-core/src/dapcn_s35c.rs`, applied from `s35c-probe.patch`; `s35c-runs.sh` writes one
log per mode).
"""
import collections
import re
import sys


_HELPERS = {}


def helper_name(caller):
    """The `fn` of `tests/common/mod.rs` a caller's line is in, read off the file."""
    f, line = caller.rsplit(":", 1)
    if f not in _HELPERS:
        names = []
        try:
            with open("rustland/" + f) as fh:
                for i, text in enumerate(fh, 1):
                    m = re.match(r"\s*pub(?:\(crate\))? fn (\w+)", text) or re.match(r"\s*fn (\w+)", text)
                    if m:
                        names.append((i, m.group(1)))
        except OSError:
            pass
        _HELPERS[f] = names
    name = "?"
    for i, n in _HELPERS[f]:
        if i <= int(line):
            name = n
    return name


def caller_class(caller, who):
    """Where a call comes from: a test's own line, a test helper, a crate's source."""
    f = caller.rsplit(":", 1)[0]
    if "/tests/common/" in f:
        return "helper:" + helper_name(caller)
    if "/tests/" in f:
        return "test"
    if f.startswith("anthill-core/src/") or f.startswith("src/"):
        # A unit test inside the crate calls from `src` too; its thread is named after the module.
        if "::tests::" in who or who.startswith("tests::"):
            return "unit-test"
        return "core:" + f.split("/src/", 1)[-1] if "/src/" in f else "core:" + f
    for crate in ("anthill-cli", "anthill-todo", "anthill-stl", "anthill-rust-gen", "anthill-cpp-gen", "anthill-smt-gen"):
        if crate in f:
            return crate
    return "other:" + f


def outcome_class(outcome):
    o = outcome
    pre = False
    if o.startswith("pre-typed|"):
        pre = True
        o = o[len("pre-typed|"):]
    nested = False
    if o.startswith("nested|"):
        nested = True
        o = o[len("nested|"):]
    if o.startswith("refused:"):
        k = "refused"
    elif o.startswith("panic:"):
        k = "panic"
    elif o.startswith("err:"):
        k = "err"
    elif o.startswith("ok-routed"):
        k = "ok-routed"
    elif o.startswith("ok-same"):
        k = "ok-same"
    else:
        k = o.split(";")[0]
    return k, pre, nested


def refusal_kind(outcome):
    """The refusal's sentence with its names taken out, so one rule's refusals group."""
    m = outcome.split("refused:", 1)[1]
    m = re.sub(r"`[^`]*`", "`_`", m)
    m = re.sub(r"\b\d+\.\.\d+\b", "_", m)
    return m[:110]


def main():
    path = sys.argv[1]
    nex = 3
    if "--examples" in sys.argv:
        nex = int(sys.argv[sys.argv.index("--examples") + 1])
    rows = []
    with open(path, errors="replace") as fh:
        for line in fh:
            parts = line.rstrip("\n").split("\t")
            if len(parts) != 7:
                continue
            door, caller, who, goals, outcome, tus, rus = parts
            rows.append((door, caller, who, goals, outcome, int(tus or 0), int(rus or 0)))

    print(f"lines: {len(rows)}")

    # 1. The doors that type: calls by caller class and outcome.
    typing_doors = ("resolve_with_stats", "resolve_goals_with_stats", "resolve_goals_with_truncation")
    table = collections.defaultdict(lambda: [0, set()])
    for door, caller, who, goals, outcome, tus, rus in rows:
        if door not in typing_doors:
            continue
        k, pre, nested = outcome_class(outcome)
        key = (caller_class(caller, who), "pre-typed" if pre else "untyped", k)
        table[key][0] += 1
        table[key][1].add(who)
    print("\n## doors that can type: calls (tests) by caller, typing carried, trial outcome")
    for key in sorted(table, key=lambda k: (k[0], k[1], k[2])):
        n, whos = table[key]
        print(f"  {key[0]:<34} {key[1]:<9} {key[2]:<16} {n:>7} ({len(whos)})")

    # 2. Refusals, by kind, at the doors and at drained queries.
    for label, doors in (("doors", typing_doors), ("drained", ("drained",))):
        kinds = collections.defaultdict(lambda: [0, set(), set(), []])
        for door, caller, who, goals, outcome, tus, rus in rows:
            if door not in doors:
                continue
            written = outcome.partition("||D:")[0]
            k, pre, nested = outcome_class(written)
            if k != "refused" or pre:
                continue
            rk = refusal_kind(written.split("|")[-1])
            e = kinds[rk]
            e[0] += 1
            e[1].add(who)
            e[2].add(who.split("::")[0])
            if len(e[3]) < nex:
                e[3].append((caller, who, goals[:120]))
        print(f"\n## refusals at {label} (untyped goals): kind, calls, tests, files")
        for rk, (n, whos, files, ex) in sorted(kinds.items(), key=lambda kv: -len(kv[1][1])):
            print(f"  [{len(whos)} tests, {len(files)} files, {n} calls] {rk}")
            for c, w, g in ex:
                print(f"      {w}  <- {c}  {g}")

    # 3. Cost of the trial typing against the run, untyped goals at the doors.
    cost = collections.defaultdict(lambda: [0, 0, 0, []])
    for door, caller, who, goals, outcome, tus, rus in rows:
        if door not in typing_doors:
            continue
        k, pre, nested = outcome_class(outcome)
        if pre or k in ("typer-internal",):
            continue
        c = cost[caller_class(caller, who)]
        c[0] += 1
        c[1] += tus
        c[2] += rus
        c[3].append(tus)
    print("\n## cost of typing untyped goals (µs): caller, calls, type total, run total, median type")
    for cc, (n, t, r, ts) in sorted(cost.items(), key=lambda kv: -kv[1][1]):
        ts.sort()
        med = ts[len(ts) // 2] if ts else 0
        print(f"  {cc:<34} {n:>7} {t:>12} {r:>12} {med:>8}")

    # 4. The lazy doors (`&self`, no typing possible there): callers.
    lazy = collections.defaultdict(lambda: [0, set()])
    for door, caller, who, goals, outcome, tus, rus in rows:
        if door != "resolve_lazy_goals":
            continue
        lazy[(caller, outcome)][0] += 1
        lazy[(caller, outcome)][1].add(who)
    print("\n## lazy doors: caller, typing carried, calls (tests)")
    for (c, o), (n, whos) in sorted(lazy.items(), key=lambda kv: -kv[1][0]):
        print(f"  {c:<60} {o:<18} {n:>7} ({len(whos)})")

    # 5. Drained queries: the written reading's outcome beside the drained one's, by caller.
    dr = collections.defaultdict(lambda: [0, set()])
    moved = collections.defaultdict(lambda: [0, set(), []])
    for door, caller, who, goals, outcome, tus, rus in rows:
        if door != "drained":
            continue
        written, _, drained = outcome.partition("||D:")
        k, pre, nested = outcome_class(written)
        dk = outcome_class(drained)[0] if drained else "-"
        dr[(caller, k, dk, nested)][0] += 1
        dr[(caller, k, dk, nested)][1].add(who)
        if drained and (k != dk or written.split(";stamped=")[-1:] != drained.split(";stamped=")[-1:]):
            key = (k, dk)
            moved[key][0] += 1
            moved[key][1].add(who)
            if len(moved[key][2]) < nex:
                moved[key][2].append((caller, who, written[:160], drained[:120]))
    print("\n## drained queries: caller, written reading, drained reading, inside a door, calls (tests)")
    for (c, k, dk, nested), (n, whos) in sorted(dr.items(), key=lambda kv: (kv[0][0], kv[0][1], kv[0][2])):
        print(f"  {c:<44} W:{k:<10} D:{dk:<10} {'nested' if nested else 'outer':<7} {n:>7} ({len(whos)})")
    if moved:
        print("\n## drained queries the written reading reads otherwise: (written, drained), calls, tests")
        for (k, dk), (n, whos, ex) in sorted(moved.items(), key=lambda kv: -len(kv[1][1])):
            print(f"  W:{k} D:{dk}  {n} calls, {len(whos)} tests")
            for c, w, wo, do in ex:
                print(f"      {w}  <- {c}\n         W {wo}\n         D {do}")

    # 6. kb.simplify: callers, rewritten or not, typed equations tried.
    sim = collections.defaultdict(lambda: [0, set()])
    r4 = collections.defaultdict(set)
    for door, caller, who, goals, outcome, tus, rus in rows:
        if door != "simplify":
            continue
        parts = outcome.split(";", 2)
        moved, tried = parts[0], int(parts[1].split("=")[1])
        trial = parts[2].split(":", 1)[0] if len(parts) > 2 else "-"
        key = (caller_class(caller, who), moved, ("typed-eq" if tried else "-") + "/" + trial)
        sim[key][0] += 1
        sim[key][1].add(who)
        if tried:
            r4[caller_class(caller, who)].add(who)
    print("\n## kb.simplify: caller, rewritten, a typed equation tried / the term typed as a host call, calls (tests)")
    for key, (n, whos) in sorted(sim.items()):
        print(f"  {key[0]:<34} {key[1]:<10} {key[2]:<22} {n:>7} ({len(whos)})")
    refused_sim = collections.defaultdict(lambda: [set(), []])
    for door, caller, who, goals, outcome, tus, rus in rows:
        if door != "simplify":
            continue
        parts = outcome.split(";", 2)
        if len(parts) > 2 and not parts[2].startswith("typed:"):
            k = re.sub(r"`[^`]*`", "`_`", parts[2])[:100]
            refused_sim[k][0].add(who)
            if len(refused_sim[k][1]) < nex:
                refused_sim[k][1].append((who, goals))
    if refused_sim:
        print("\n## kb.simplify terms that do not type as a host call: kind, tests")
        for k, (whos, ex) in sorted(refused_sim.items(), key=lambda kv: -len(kv[1][0])):
            print(f"  [{len(whos)} tests] {k}")
            for w, g in ex:
                print(f"      {w}  {g}")
    for cc, whos in sorted(r4.items()):
        print(f"  typed equation tried, {cc}: " + ", ".join(sorted(whos)))

    # 7. Caps reached and typer-internal callers.
    caps = collections.Counter(caller for door, caller, who, goals, outcome, tus, rus in rows if door == "cap")
    if caps:
        print("\n## capped (more than 20 calls per caller and test): caller, tests")
        for c, n in caps.most_common():
            print(f"  {c:<60} {n:>6}")
    ti = collections.Counter(caller for door, caller, who, goals, outcome, tus, rus in rows if outcome == "typer-internal")
    if ti:
        print("\n## typer-internal callers (not typed): caller, tests")
        for c, n in ti.most_common():
            print(f"  {c:<60} {n:>6}")


if __name__ == "__main__":
    main()
