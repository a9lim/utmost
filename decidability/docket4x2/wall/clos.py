#!/usr/bin/env python3
"""clos.py MACHINE SIDE [-M MAXLEN]: the closure of the blank region under excursions (every entry
state), words up to MAXLEN cells; per length: words, the most overshoot (furthest cell past the word),
the most steps. Shows whether the reachable region words have bounded overshoot."""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'steppot2'))
import ret, region
from probe import exc
a = sys.argv[1:]; m = a.pop(0); side = a.pop(0); M = int(a[a.index('-M') + 1]) if '-M' in a else 18
if side == 'L': m = ret.reflect_machine(m)
T = region.parse(m); closed = ret.closed_for(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
words = {(): 0}; todo = [()]; stat = {}
while todo:
    w = todo.pop()
    for q in qin:
        kind, q2, w2, t, ov, fr = exc(T, q, w, 200000, len(w) + 80, closed)
        s = stat.setdefault(len(w), [0, -9, 0]); s[1] = max(s[1], ov); s[2] = max(s[2], t)
        if kind == 'exit' and len(w2) <= M and w2 not in words:
            words[w2] = 1; todo.append(w2)
for w in words: stat[len(w)][0] += 1
print(m, ' '.join('%d:%d/%d/%d' % (L, *stat[L]) for L in sorted(stat)))
