"""Run schain on a base table with every subset of K entries freed.
usage: python3 free.py BASE m k K [N]"""
import sys, subprocess, itertools
base, m, k, K = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
N = sys.argv[5] if len(sys.argv) > 5 else "30"
rows = base.split("_")
ents = [(q, s) for q in range(len(rows)) for s in range(k) if rows[q][3*s:3*s+3] != "---"]
seen = set(); tot = 0
for sub in itertools.combinations(ents, K):
    r = [list(x) for x in rows]
    for q, s in sub: r[q][3*s:3*s+3] = list("---")
    seed = "_".join("".join(x) for x in r)
    out = subprocess.run(["./schain", str(m), str(k), N, "0", "6", "200", seed], capture_output=True, text=True)
    for line in out.stdout.split():
        if line not in seen:
            seen.add(line); print(line, "freed", sub, flush=True)
    tot += 1
print("subsets", tot, "distinct passing", len(seen))
