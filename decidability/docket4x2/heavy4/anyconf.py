#!/usr/bin/env python3
"""anyconf.py MACHINE SIDE COUNT MAXLEN: from random region configurations (any state, any head
cell in the region, any content), does the run reach the wall or halt? (heavy4)"""
import sys, random
sys.path.insert(0, '.')
from probe import reflect, parse
m, side, cnt, mx = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
if side == 'L': m = reflect(m)
T = parse(m)
random.seed(2)
from collections import Counter
c = Counter(); worst = 0; bad = []
for i in range(cnt):
    L = random.randint(1, mx)
    tape = {j + 1: random.randint(0, 1) for j in range(L)}
    pos = random.randint(1, L); q = random.randint(0, 3); q0, p0, t0 = q, pos, dict(tape)
    for t in range(10**6):
        tr = T[q, tape.get(pos, 0)]
        if tr is None: c['halt'] += 1; break
        wr, d, q = tr; tape[pos] = wr; pos += d
        if pos == 0: c['exit'] += 1; break
    else:
        c['long'] += 1
        if len(bad) < 3: bad.append(('ABCD'[q0], p0, ''.join(str(t0[j]) for j in sorted(t0))))
    worst = max(worst, t)
print(m, dict(c), worst, bad)
