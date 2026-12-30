#!/usr/bin/env python3
"""span.py H N: over no-00 words to N cells, per entry state and length: the most cells past the
word's end the head reaches, the most the exit word grows, and whether every exit word is no-00."""
import sys
from fx import *
h, N = int(sys.argv[1]), int(sys.argv[2])
T = machine(h)
for L in range(N + 1):
    row = []
    for q in entries(T):
        mo = mg = 0; bad = 0; hal = 0; cnt = 0; st = 0
        for w in words(L):
            if len(w) != L: continue
            r = exc(T, q, w, info=True)
            cnt += 1
            if r[0] == 'exit':
                mg = max(mg, len(r[2]) - L)
                if not no00(r[2]): bad += 1
            elif r[0] == 'halt': hal += 1
            else: bad += 1000
            mo = max(mo, r[4] - L); st = max(st, r[3])
        row.append('%s over %d grow %d bad %d halt %d/%d steps %d' % (Q(q), mo, mg, bad, hal, cnt, st))
    print(L, ' | '.join(row), flush=True)
