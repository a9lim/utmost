#!/usr/bin/env python3
"""allw.py MACHINE SIDE N: excursions over EVERY word up to N cells (00s allowed): how they end,
and whether the exit word has a 00 (heavy4)."""
import sys, itertools
sys.path.insert(0, '.')
from probe import reflect, parse, excursion
m, side, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
if side == 'L': m = reflect(m)
T = parse(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
from collections import Counter
c = Counter(); ex = []
for L in range(n + 1):
    for bits in itertools.product((0, 1), repeat=L):
        if bits and bits[-1] == 0: continue
        for q in qin:
            k, q2, w2, t, far = excursion(T, q, bits, N=20000)
            key = k
            if k == 'exit':
                key = 'exit00' if '00' in ''.join(map(str, w2)) else 'exit'
            if k not in ('exit', 'halt') and len(ex) < 5: ex.append(('ABCD'[q], ''.join(map(str, bits)), k, t, far))
            c[key, '00' in ''.join(map(str, bits))] += 1
print(m, dict(c)); print(ex)
