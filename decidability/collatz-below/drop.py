"""Drop one state from a table: its row goes, entries pointing to it are
freed, the rest renamed; then free K more entries and run schain.
usage: python3 drop.py BASE k K [N]"""
import sys, subprocess, itertools
base, k, K = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
N = sys.argv[4] if len(sys.argv) > 4 else "30"
rows = base.split("_"); m = len(rows)
for x in range(1, m):           # never drop A, the start
    keep = [q for q in range(m) if q != x]
    ren = {q: i for i, q in enumerate(keep)}
    new = []
    for q in keep:
        r = ""
        for s in range(k):
            e = rows[q][3*s:3*s+3]
            if e == "---" or e[2] == "Z": r += e
            elif ord(e[2]) - 65 == x: r += "---"
            else: r += e[0] + e[1] + chr(65 + ren[ord(e[2]) - 65])
        new.append(r)
    ents = [(q, s) for q in range(m - 1) for s in range(k) if new[q][3*s:3*s+3] != "---"]
    seen = set()
    for sub in itertools.combinations(ents, K):
        r = [list(t) for t in new]
        for q, s in sub: r[q][3*s:3*s+3] = list("---")
        seed = "_".join("".join(t) for t in r)
        try:
            out = subprocess.run(["./schain", str(m - 1), str(k), N, "0", "6", "200", seed], capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired:
            print("timeout", chr(65 + x), sub, flush=True); continue
        for line in out.stdout.split():
            if line not in seen:
                seen.add(line); print("drop", chr(65 + x), line, "freed", sub, flush=True)
    print("drop", chr(65 + x), "seed", "_".join(new), "K", K, "passing", len(seen), flush=True)
