#!/usr/bin/env python3
"""spanall.py MACHINE SIDE N: overshoot (furthest cell - word length) over EVERY word up to N
(00s allowed) and every entry state; and over random configurations (heavy4)."""
import sys, itertools, random
sys.path.insert(0, '.')
from probe import reflect, parse, excursion
m, side, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
if side == 'L': m = reflect(m)
T = parse(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
out = []
for L in range(n + 1):
    mx = -99
    for bits in itertools.product((0, 1), repeat=L):
        if bits and bits[-1] == 0: continue
        for q in qin:
            k, q2, w2, t, far = excursion(T, q, bits)
            mx = max(mx, far - L)
    out.append('%d:%d' % (L, mx))
print('words', ' '.join(out))
random.seed(3); mx = -99
for i in range(20000):
    L = random.randint(1, 60)
    tape = {j + 1: random.randint(0, 1) for j in range(L)}
    while L and tape[L] == 0: L -= 1
    pos = random.randint(1, max(L, 1)); q = random.randint(0, 3); far = pos
    for t in range(10**6):
        tr = T[q, tape.get(pos, 0)]
        if tr is None: break
        wr, d, q = tr; tape[pos] = wr; pos += d; far = max(far, pos)
        if pos == 0: break
    mx = max(mx, far - L)
print('random configs: max overshoot', mx)
