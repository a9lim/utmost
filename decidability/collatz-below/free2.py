"""Base table with some entries fixed; free every subset of K of the
others (never the fixed ones) and run schain.
usage: python3 free2.py BASE m K FIXED [N]   FIXED like A0,C0"""
import sys, subprocess, itertools
base, m, K, fixed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4].split(",")
N = sys.argv[5] if len(sys.argv) > 5 else "30"
k = 2
rows = base.split("_")
fx = {(ord(f[0]) - 65, int(f[1])) for f in fixed if f}
ents = [(q, s) for q in range(len(rows)) for s in range(k) if rows[q][3*s:3*s+3] != "---" and (q, s) not in fx]
seen = set(); tot = 0
for sub in itertools.combinations(ents, K):
    r = [list(x) for x in rows]
    for q, s in sub: r[q][3*s:3*s+3] = list("---")
    seed = "_".join("".join(x) for x in r)
    out = subprocess.run(["./schain", str(m), str(k), N, "0", "6", "200", seed], capture_output=True, text=True)
    for line in out.stdout.split():
        if line not in seen:
            seen.add(line); print(line, "freed", ["ABCDEFGH"[q] + str(s) for q, s in sub], flush=True)
    tot += 1
print("subsets", tot, "distinct passing", len(seen), flush=True)
