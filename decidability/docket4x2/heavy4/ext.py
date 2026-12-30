#!/usr/bin/env python3
"""ext.py MACHINE SIDE STATE WORD: an excursion's frontier extensions: at each new cell, the time,
the state, and the tape (heavy4)."""
import sys
sys.path.insert(0, '.')
from probe import reflect, parse
m, side, q, w = sys.argv[1:5]
if side == 'L': m = reflect(m)
T = parse(m); q = ord(q) - 65
tape = {i+1: int(c) for i, c in enumerate(w)}; pos = 1; R = len(w); t = 0
while True:
    tr = T[q, tape.get(pos, 0)]
    if tr is None: print('halt', t, pos); break
    wr, d, q2 = tr; tape[pos] = wr; pos += d; t += 1; q = q2
    if pos == 0: print('exit', t); break
    if pos > R:
        R = pos
        hi = max([k for k, v in tape.items() if v] + [pos])
        print('%5d new %3d %s |%s' % (t, pos, 'ABCD'[q], ''.join(('[%d]' % tape.get(i, 0)) if i == pos else str(tape.get(i, 0)) for i in range(1, hi + 1))))
