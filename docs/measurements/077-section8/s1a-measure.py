"""077 S1(a): the load cost of SortDomain/Fillable rows for every sort (ANTHILL_077_ALL_ROWS), release CLI,
min of N runs per configuration; each load's [load_timing] phases summed per block (a block starts at
scan_definitions), and the phases the rows reach shown."""
import subprocess, re, sys, os, time
R = "/home/rssh/packages/rssh/anthill/rustland/target/release/anthill"
N = int(os.environ.get("N", "9"))
progs = sys.argv[1:]
unit = {"ns": 1e-6, "µs": 1e-3, "ms": 1.0, "s": 1000.0}
def run(prog, all_rows):
    env = dict(os.environ, ANTHILL_LOAD_TIMING="1")
    if all_rows: env["ANTHILL_077_ALL_ROWS"] = "1"
    else: env.pop("ANTHILL_077_ALL_ROWS", None)
    t0 = time.perf_counter()
    p = subprocess.run([R, "load"] + prog.split(), env=env, capture_output=True, text=True)
    wall = (time.perf_counter() - t0) * 1000
    blocks = []
    for line in p.stderr.splitlines():
        m = re.match(r'\[load_timing\]\s+(.*?): ([0-9.]+)(ns|µs|ms|s)$', line)
        if not m: continue
        name, v, u = m.group(1), float(m.group(2)), m.group(3)
        if name.startswith("scan_definitions"): blocks.append({})
        if blocks: blocks[-1][name] = blocks[-1].get(name, 0) + v * unit[u]
    ok = p.returncode == 0
    return wall, blocks, ok, p.stdout.strip()[-80:]
watch = ["sort_domain_derive::run", "type_check_sorts", "check_provider_requires", "eq_derive::run", "check_provider_operations"]
for prog in progs:
    for all_rows in (False, True):
        runs = [run(prog, all_rows) for _ in range(N)]
        walls = [r[0] for r in runs]
        nb = len(runs[0][1])
        print(f"== {prog} all_rows={all_rows}: ok={runs[0][2]} ({runs[0][3]}) wall min {min(walls):.1f} ms")
        for b in range(nb):
            tot = min(sum(r[1][b].values()) for r in runs if len(r[1]) > b)
            parts = []
            for w in watch:
                ks = [k for k in runs[0][1][b] if k.startswith(w)]
                vals = [min(sum(r[1][b].get(k, 0) for k in ks) for r in runs if len(r[1]) > b)]
                parts.append(f"{w} {vals[0]:.1f}")
            print(f"   load {b+1}: phases min {tot:.1f} ms | " + "; ".join(parts))
