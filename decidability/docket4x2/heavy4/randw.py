#!/usr/bin/env python3
"""randw.py MACHINE SIDE COUNT MAXLEN [P1]: excursions from random words (each cell 1 with
probability P1), any word; reports ends and the slowest (heavy4)."""
import sys, random
sys.path.insert(0, '.')
from probe import reflect, parse, excursion
m, side, cnt, mx = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
p1 = float(sys.argv[5]) if len(sys.argv) > 5 else 0.5
if side == 'L': m = reflect(m)
T = parse(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
random.seed(1)
from collections import Counter
c = Counter(); worst = (0, None); bad = []
for i in range(cnt):
    L = random.randint(1, mx)
    w = [1 if random.random() < p1 else 0 for _ in range(L)]
    while w and w[-1] == 0: w.pop()
    for q in qin:
        k, q2, w2, t, far = excursion(T, q, tuple(w), N=10**6)
        c[k] += 1
        if k == 'long' and len(bad) < 3: bad.append(('ABCD'[q], ''.join(map(str, w))))
        if t > worst[0]: worst = (t, len(w), far - len(w))
print(m, dict(c), 'slowest steps,len,overshoot', worst, bad)
