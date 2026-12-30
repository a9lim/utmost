#!/usr/bin/env python3
"""growth.py MACHINE SIDE N: over excursions from no-00 words up to N cells: the largest
(rest length at a later sub-excursion entry) - (len w - first token) and the largest
(exit word length) - (len w), by word length (heavy4)."""
import sys
sys.path.insert(0, '.')
from probe import reflect, parse, words
m, side, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
if side == 'L': m = reflect(m)
T = parse(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
res = {}
for w in words(n):
    if not w: continue
    k = 1 if w[0] == 1 else 2
    for q0 in qin:
        tape = {i+1: c for i, c in enumerate(w)}; pos = 1; q = q0; g = -99; first = True
        for t in range(200000):
            tr = T[q, tape.get(pos, 0)]
            if tr is None: ex = None; break
            wr, d, q = tr; tape[pos] = wr; pos += d
            if pos == 0:
                hi = max([c for c, v in tape.items() if v] + [0]); ex = hi - len(w); break
            if pos == k + 1 and d > 0:
                if not first:
                    hi = max([c for c, v in tape.items() if v] + [k])
                    g = max(g, hi - len(w))
                first = False
        r = res.setdefault(len(w), [-99, -99])
        r[0] = max(r[0], g); r[1] = max(r[1], ex if ex is not None else -99)
print(m, ' '.join('%d:%d/%d' % (L, a, b) for L, (a, b) in sorted(res.items())))
