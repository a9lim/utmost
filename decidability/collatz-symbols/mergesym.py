"""Madison's (2, 7) with one symbol merged into another, as (2, 6) seeds.

For each pair i -> j (i = 2..6, j != i): every write of i becomes a write
of j, the row entries for i go, and where the entries for i and j
disagree the merged entry is left free; then each set of up to F other
entries (F = 1 by default) is freed as well. Each seed goes to merge.c (the
binary path is the first argument) for the given input offset e, head on
the first cell, HALTK as in the environment. Prints the seeds that find a
table, and a count.

    python3 mergesym.py MERGE_BINARY [e [timeout_s [F]]]
"""
import itertools
import os
import subprocess
import sys

M27 = "5RB2RB6LA4LB0RA0RZ---_1LA3RB0RA1LB1LA1RB5RB"


def parse(spec):
    rows = spec.split("_")
    return [[rows[q][3 * s:3 * s + 3] for s in range(len(rows[q]) // 3)] for q in range(len(rows))]


def merged(i, j):
    t = parse(M27)
    keep = [s for s in range(7) if s != i]
    ren = {s: n for n, s in enumerate(keep)}
    ren[i] = ren[j]
    out = []
    for q in range(2):
        row = []
        for s in keep:
            e = t[q][s]
            if s == j and t[q][i] != "---" and t[q][i] != e:
                e2 = t[q][i]
                if e == "---":
                    e = e2
                else:
                    e = "???"  # disagreement: free
            row.append(e)
        out.append(row)
    for q in range(2):
        for n, e in enumerate(out[q]):
            if e in ("---", "???"):
                out[q][n] = "---"
            elif e[2] == "Z":
                out[q][n] = "1RZ"
            else:
                out[q][n] = str(ren[int(e[0])]) + e[1:]
    return out


def spec_of(t):
    return "_".join("".join(r) for r in t)


def run(binary, spec, e, tmo):
    try:
        r = subprocess.run([binary, "2", "6", "26", "0", str(e), "2", "4", "200", spec],
                           capture_output=True, text=True, timeout=tmo, env=os.environ)
    except subprocess.TimeoutExpired:
        return None, ""
    found = 0
    for line in r.stderr.splitlines():
        if line.startswith("m="):
            found = int(line.split("found=")[1])
    return found, r.stdout


binary = sys.argv[1]
e = int(sys.argv[2]) if len(sys.argv) > 2 else 0
tmo = float(sys.argv[3]) if len(sys.argv) > 3 else 20
F = int(sys.argv[4]) if len(sys.argv) > 4 else 1
runs = timeouts = hits = 0
for i in range(2, 7):
    for j in range(7):
        if j == i:
            continue
        base = merged(i, j)
        defined = [(q, s) for q in range(2) for s in range(6) if base[q][s] != "---"]
        seeds = []
        for f in range(F + 1):
            for drop in itertools.combinations(defined, f):
                t = [r[:] for r in base]
                for q, s in drop:
                    t[q][s] = "---"
                seeds.append(spec_of(t))
        for sp in seeds:
            f, out = run(binary, sp, e, tmo)
            runs += 1
            if f is None:
                timeouts += 1
                print("timeout", i, j, sp)
            elif f:
                hits += 1
                print("FOUND", i, j, sp)
                print(out)
print("runs", runs, "timeouts", timeouts, "hits", hits)
