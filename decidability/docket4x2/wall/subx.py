#!/usr/bin/env python3
"""subx.py MACHINE SIDE [-M MAXLEN]: per excursion over the closure words, the most sub-excursions
any one level makes (crossings p -> p+1 within one visit-interval at p), and the distribution."""
import sys, os
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'steppot2'))
import ret, region
a = sys.argv[1:]; m = a.pop(0); side = a.pop(0); M = int(a[a.index('-M') + 1]) if '-M' in a else 14
if side == 'L': m = ret.reflect_machine(m)
T = region.parse(m); closed = ret.closed_for(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
def run(q, w):
    tape = {i + 1: c for i, c in enumerate(w)}; pos = 1
    stack = [[1, 0]]  # (level, number of sub-calls made)
    worst = 0
    for t in range(200000):
        if region.in_closed(closed, q, tape, pos): return 'S', None, worst
        tr = T[q, tape.get(pos, 0)]
        if tr is None: return 'H', None, worst
        b, d, q = tr; tape[pos] = b; pos += d
        if d > 0:
            stack[-1][1] += 1; worst = max(worst, stack[-1][1]); stack.append([pos, 0])
        else:
            stack.pop()
            if not stack:
                hi = max(list(tape) + [0])
                return 'R', tuple(region.trim([tape.get(i, 0) for i in range(1, hi + 1)])), worst
    return '?', None, worst
words = {()}; todo = [()]; stat = Counter(); per = {}
while todo:
    w = todo.pop()
    for q in qin:
        k, w2, wo = run(q, w)
        stat[wo] += 1; per[len(w)] = max(per.get(len(w), 0), wo)
        if k == 'R' and len(w2) <= M and w2 not in words:
            words.add(w2); todo.append(w2)
print(m, dict(sorted(stat.items())), [per[L] for L in sorted(per)])
