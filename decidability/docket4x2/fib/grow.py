#!/usr/bin/env python3
"""grow.py H STATE WORD: the steps at which an excursion writes past its furthest cell so far."""
import sys
from fx import *
h, q, w = int(sys.argv[1]), ord(sys.argv[2]) - 65, tuple(int(c) for c in sys.argv[3])
T = machine(h)
tape = {i + 1: c for i, c in enumerate(w)}
pos = 1; ext = len(w)
for t in range(10 ** 6):
    tr = T[q, tape.get(pos, 0)]
    if tr is None: print('halt at', t, 'pos', pos); break
    wr, d, q2 = tr
    if pos > ext and wr == 1:
        ext = pos
        print('%5d %s grow to %d: %s' % (t, Q(q), ext, ''.join(str(tape.get(i, 0)) if i != pos else '[%d]' % tape.get(i, 0) for i in range(1, ext + 2))))
    tape[pos] = wr; pos += d; q = q2
    if pos == 0: print('exit', t + 1); break
