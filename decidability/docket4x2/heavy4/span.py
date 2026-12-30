#!/usr/bin/env python3
"""span.py MACHINE SIDE N: furthest cell minus word length, over no-00 words up to N (heavy4)."""
import sys
sys.path.insert(0, '.')
from probe import reflect, parse, words, excursion
m, side, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
if side == 'L': m = reflect(m)
T = parse(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
out = []
for L in range(n + 1):
    mx = -99; arg = None
    for w in words(L):
        if len(w) != L: continue
        for q in qin:
            k, q2, w2, t, far = excursion(T, q, w)
            if far - L > mx: mx, arg = far - L, ('ABCD'[q], ''.join(map(str, w)), k)
    out.append('%d:%d' % (L, mx))
print(m, ' '.join(out), arg)
