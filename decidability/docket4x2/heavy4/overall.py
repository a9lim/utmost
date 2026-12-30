#!/usr/bin/env python3
"""overall.py MACHINE SIDE N: max overshoot (furthest cell reached minus the word's extent) and
max steps of the wall machine, over EVERY configuration with the head on the word: every word of
at most N cells (00s allowed, ending in 1 or empty), every state, every head cell (heavy4)."""
import sys, itertools
sys.path.insert(0, '.')
from probe import reflect, parse
m, side, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
if side == 'L': m = reflect(m)
T = parse(m)
res = {}
for L in range(n + 1):
    mo, ms, arg = -99, 0, None
    for bits in itertools.product((0, 1), repeat=L):
        if bits and bits[-1] == 0: continue
        for q in range(4):
            for p0 in range(1, L + 2):
                tape = {i + 1: c for i, c in enumerate(bits)}; pos = p0; far = pos; qq = q
                for t in range(10**6):
                    tr = T[qq, tape.get(pos, 0)]
                    if tr is None: break
                    wr, d, qq = tr; tape[pos] = wr; pos += d; far = max(far, pos)
                    if pos == 0: break
                else:
                    print('LONG', bits, q, p0); t = -1
                if far - L > mo: mo, arg = far - L, (''.join(map(str, bits)), 'ABCD'[q], p0)
                ms = max(ms, t)
    res[L] = (mo, ms, arg)
    print(L, mo, ms, arg, flush=True)
