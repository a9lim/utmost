#!/usr/bin/env python3
"""entryall.py MACHINE SIDE N: excursions from every entry state on EVERY word up to N cells
(00s allowed): max overshoot (furthest cell minus the word's extent) and max steps, by length;
and whether the exit word keeps no-00 when the start word had none (heavy4)."""
import sys, itertools
sys.path.insert(0, '.')
from probe import reflect, parse
m, side, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
if side == 'L': m = reflect(m)
T = parse(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
out = []
for L in range(n + 1):
    mo = ms = 0; arg = None
    for bits in itertools.product((0, 1), repeat=L):
        if bits and bits[-1] == 0: continue
        for q in qin:
            tape = dict(enumerate(bits, 1)); pos = 1; far = 1; qq = q
            for t in range(10**6):
                tr = T[qq, tape.get(pos, 0)]
                if tr is None: break
                wr, d, qq = tr; tape[pos] = wr; pos += d
                if pos > far: far = pos
                if pos == 0: break
            if far - L > mo: mo, arg = far - L, ''.join(map(str, bits)) + 'ABCD'[q]
            if t > ms: ms = t
    out.append('%d:%d/%d' % (L, mo, ms))
    print(L, mo, ms, arg, flush=True)
