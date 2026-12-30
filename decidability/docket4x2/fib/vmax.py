#!/usr/bin/env python3
"""vmax.py H N: over no-00 words to N cells and entry states, the largest ratio of the tape's
lazy-Fibonacci value (cells 1.., weights 1, 2, 3, 5, ...) inside an excursion to its value at the
start, and the same for the value at the exit."""
import sys
from fx import *
h, N = int(sys.argv[1]), int(sys.argv[2])
T = machine(h)
F = [1, 2]
while len(F) < 200: F.append(F[-1] + F[-2])
for L in range(1, N + 1):
    best = {}
    for w in words(L):
        if len(w) != L: continue
        for q in entries(T):
            tape = {i + 1: c for i, c in enumerate(w)}
            V0 = sum(F[i] for i, c in enumerate(w) if c)
            V = V0; mx = V; pos = 1; qq = q; res = None
            for t in range(10 ** 6):
                tr = T[qq, tape.get(pos, 0)]
                if tr is None: res = 'halt'; break
                wr, d, qq = tr
                old = tape.get(pos, 0)
                V += (wr - old) * F[pos - 1]
                tape[pos] = wr; pos += d
                mx = max(mx, V)
                if pos == 0: res = 'exit'; break
            r = mx / V0
            if r > best.get(q, (0,))[0]: best[q] = (r, S(w), res, V / V0)
    print(L, '  '.join('%s %.2f %s %s %.2f' % (Q(q), *best[q]) for q in sorted(best)), flush=True)
