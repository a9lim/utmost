#!/usr/bin/env python3
"""ops.py H STATE WORD: the sub-excursions of one excursion, by the cell they start on: for each
cell the entry states of the excursions entered there in order (an excursion entered at cell i
is a right move onto i)."""
import sys
from fx import *
from collections import defaultdict
h, q, w = int(sys.argv[1]), ord(sys.argv[2]) - 65, tuple(int(c) for c in sys.argv[3])
T = machine(h)
tape = {i + 1: c for i, c in enumerate(w)}
pos = 1
ops = defaultdict(list); ops[1].append(Q(q))
res = None
for t in range(10 ** 6):
    tr = T[q, tape.get(pos, 0)]
    if tr is None: res = 'halt'; break
    wr, d, q = tr
    tape[pos] = wr; pos += d
    if d > 0: ops[pos].append(Q(q))
    if pos == 0: res = 'exit'; break
print(res, len(w))
for c in sorted(ops):
    print('%3d %s%s' % (c, '*' if c > len(w) else ' ', ''.join(ops[c])))
