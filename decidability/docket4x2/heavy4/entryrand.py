#!/usr/bin/env python3
"""entryrand.py MACHINE SIDE R MAXLEN [SEED]: excursions from every entry state on R random words
(lengths up to MAXLEN, density of 1s drawn per word): max overshoot past the word's extent,
max steps, and any excursion that runs past 10^7 steps (heavy4)."""
import sys, random
sys.path.insert(0, '.')
from probe import reflect, parse
m, side, R, ML = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
random.seed(int(sys.argv[5]) if len(sys.argv) > 5 else 1)
if side == 'L': m = reflect(m)
T = parse(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
mo, ms, arg = 0, 0, None
for i in range(R):
    L = random.randint(1, ML); p = random.random()
    w = [1 if random.random() < p else 0 for _ in range(L)]
    while w and w[-1] == 0: w.pop()
    L = len(w)
    for q in qin:
        tape = dict(enumerate(w, 1)); pos = 1; far = 1; qq = q
        for t in range(10**7):
            tr = T[qq, tape.get(pos, 0)]
            if tr is None: break
            wr, d, qq = tr; tape[pos] = wr; pos += d
            if pos > far: far = pos
            if pos == 0: break
        else: print('LONG', w, q)
        if far - L > mo: mo, arg = far - L, (''.join(map(str, w)), 'ABCD'[q])
        ms = max(ms, t)
print(m, 'max overshoot', mo, 'max steps', ms, arg)
