import sys
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exc import setup, trace, s
m0, side, maxlen = sys.argv[1], sys.argv[2], int(sys.argv[3])
m, T, closed, qin = setup(m0, side)
seen = {()}; frontier = [()]; outs = {}
while frontier:
    nf = []
    for w in frontier:
        for q in qin:
            kind, q2, tape, pos, tr = trace(T, q, w, N=10**6, K=len(w)+60, closed=closed)
            if kind != 'exit': outs[kind] = outs.get(kind, 0) + 1; continue
            hi = max([k for k, v in tape.items() if v] + [0])
            w2 = tuple(tape.get(i, 0) for i in range(1, hi + 1))
            if len(w2) <= maxlen and w2 not in seen:
                seen.add(w2); nf.append(w2)
    frontier = nf
print(m0, 'reachable', len(seen), outs)
byl = {}
for w in seen: byl.setdefault(len(w), []).append(s(w))
for L in sorted(byl)[:maxlen+1]:
    ws = sorted(byl[L]); print(L, len(ws), ' '.join(ws[:12]))
