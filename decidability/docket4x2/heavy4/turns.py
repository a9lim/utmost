#!/usr/bin/env python3
"""turns.py MACHINE SIDE N: the head's path in an excursion as its turning cells, for the slowest
no-00 word of each length (heavy4)."""
import sys
sys.path.insert(0, '.')
from probe import reflect, parse, words, excursion
m, side, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
if side == 'L': m = reflect(m)
T = parse(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
def path(q, w):
    tape = {i+1: c for i, c in enumerate(w)}; pos = 1; d0 = None; turns = [(1, 'ABCD'[q])]
    while True:
        tr = T[q, tape.get(pos, 0)]
        if tr is None: turns.append(('H', pos)); return turns
        wr, d, q = tr; tape[pos] = wr
        if d0 is not None and d != d0: turns.append(pos)
        d0 = d; pos += d
        if pos == 0: turns.append('X'); return turns
for L in range(n + 1):
    best = None
    for w in words(L):
        if len(w) != L: continue
        for q in qin:
            k, q2, w2, t, far = excursion(T, q, w)
            if best is None or t > best[0]: best = (t, q, w)
    t, q, w = best
    p = path(q, w)
    print(L, t, 'ABCD'[q], ''.join(map(str, w)), len(p), p[:40])
