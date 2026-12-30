#!/usr/bin/env python3
"""trace.py H STATE WORD: one excursion, every configuration (head in brackets)."""
import sys
from fx import *
h, q, w = int(sys.argv[1]), ord(sys.argv[2]) - 65, tuple(int(c) for c in sys.argv[3])
T = machine(h)
tape = {i + 1: c for i, c in enumerate(w)}
pos = 1
for t in range(100000):
    hi = max([k for k, v in tape.items() if v] + [pos, len(w)])
    s = ''.join(('[%d]' % tape.get(i, 0)) if i == pos else ' %d ' % tape.get(i, 0) for i in range(1, hi + 2))
    print('%4d %s %s' % (t, Q(q), s))
    tr = T[q, tape.get(pos, 0)]
    if tr is None:
        print('halt'); break
    wr, d, q = tr
    tape[pos] = wr; pos += d
    if pos == 0:
        print('exit', Q(q), S(trim([tape.get(i, 0) for i in range(1, hi + 2)]))); break
