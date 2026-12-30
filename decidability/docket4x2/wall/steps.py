#!/usr/bin/env python3
"""steps.py MACHINE SIDE [-n N]: the longest excursion (steps, furthest cell) per word length, over the kinv language."""
import sys, os, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'steppot2'))
import ret, region
from probe import exc
a = sys.argv[1:]; m = a.pop(0); side = a.pop(0); n = int(a[a.index('-n') + 1]) if '-n' in a else 12
if side == 'L': m = ret.reflect_machine(m)
T = region.parse(m); closed = ret.closed_for(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
words = {()}; todo = [()]
while todo:
    w = todo.pop()
    for q in qin:
        r = region.excursion(T, q, w, 20000, 54, closed)
        if r[0] == 'exit' and len(r[2]) <= 14 and r[2] not in words:
            words.add(r[2]); todo.append(r[2])
K = 3
pad = lambda s: '^' * (K - 1) + s + '$'
facs = {pad(''.join(map(str, w)))[i:i + K] for w in words for i in range(len(pad(''.join(map(str, w)))) - K + 1)}
inlang = lambda s: all(pad(s)[i:i + K] in facs for i in range(len(pad(s)) - K + 1))
out = []
for L in range(n + 1):
    best = (0, 0, 0)
    for bits in itertools.product('01', repeat=L):
        s = ''.join(bits)
        if (s and s[-1] == '0') or not inlang(s): continue
        for q in qin:
            kind, q2, w2, t, ov, fr = exc(T, q, tuple(map(int, s)), 200000, L + 80, closed)
            best = max(best, (t, ov, L + ov))
    out.append('%d:%d/%d' % (L, best[0], best[2]))
print(m, ' '.join(out))
