#!/usr/bin/env python3
"""cross.py MACHINE SIDE N: largest crossing count at any boundary inside an excursion, over every
no-00 word up to N cells and every entry state (heavy4 lane). By word length."""
import sys
sys.path.insert(0, '.')
from probe import reflect, parse, words
def cross(T, q, w, N=100000):
    tape = {i+1: c for i, c in enumerate(w)}
    pos = 1; cnt = {}
    for t in range(N):
        tr = T[q, tape.get(pos, 0)]
        if tr is None: return 'halt', cnt
        wr, d, q = tr
        tape[pos] = wr
        b = pos if d > 0 else pos - 1
        cnt[b] = cnt.get(b, 0) + 1
        pos += d
        if pos == 0: return 'exit', cnt
    return 'long', cnt
m, side, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
if side == 'L': m = reflect(m)
T = parse(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
for L in range(n + 1):
    mx = 0
    for w in words(L):
        if len(w) != L: continue
        for q in qin:
            k, c = cross(T, q, w)
            mx = max([mx] + [v for b, v in c.items() if b >= 1])
    print(L, mx, end='; ')
print()
