#!/usr/bin/env python3
"""closturns.py MACHINE SIDE [-M MAXLEN]: turns (direction changes) per excursion over the closure words,
per length: the most turns, and the most crossings of any one boundary."""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'steppot2'))
import ret, region
a = sys.argv[1:]; m = a.pop(0); side = a.pop(0); M = int(a[a.index('-M') + 1]) if '-M' in a else 16
if side == 'L': m = ret.reflect_machine(m)
T = region.parse(m); closed = ret.closed_for(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
def run(q, w):
    tape = {i + 1: c for i, c in enumerate(w)}; pos = 1; last = None; nt = 0; cr = {}
    for t in range(200000):
        if region.in_closed(closed, q, tape, pos): return 'S', None, nt, max(cr.values() or [0])
        tr = T[q, tape.get(pos, 0)]
        if tr is None: return 'H', None, nt, max(cr.values() or [0])
        b, d, q = tr; tape[pos] = b
        bd = pos if d > 0 else pos - 1
        cr[bd] = cr.get(bd, 0) + 1
        pos += d
        if last is not None and d != last: nt += 1
        last = d
        if pos == 0:
            hi = max(list(tape) + [0])
            return 'R', region.trim([tape.get(i, 0) for i in range(1, hi + 1)]), nt, max(cr.values() or [0])
    return '?', None, nt, 0
words = {(): 0}; todo = [()]; stat = {}
while todo:
    w = todo.pop()
    for q in qin:
        k, w2, nt, mc = run(q, w)
        s = stat.setdefault(len(w), [0, 0]); s[0] = max(s[0], nt); s[1] = max(s[1], mc)
        if k == 'R' and len(w2) <= M and w2 not in words:
            words[w2] = 1; todo.append(w2)
print(m, ' '.join('%d:%d/%d' % (L, *stat[L]) for L in sorted(stat)))
