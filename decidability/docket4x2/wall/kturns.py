#!/usr/bin/env python3
"""kturns.py MACHINE SIDE -k K [-grow G] [-test T]: the K-testable language of the closure (as kinv.py),
checked for invariance on its words up to T cells, with the most turns per excursion per length."""
import sys, os, itertools
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'steppot2'))
import ret, region
a = sys.argv[1:]; m = a.pop(0); side = a.pop(0)
K = int(a[a.index('-k') + 1]) if '-k' in a else 4
G = int(a[a.index('-grow') + 1]) if '-grow' in a else 16
Tl = int(a[a.index('-test') + 1]) if '-test' in a else 16
if side == 'L': m = ret.reflect_machine(m)
T = region.parse(m); closed = ret.closed_for(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
def run(q, w):
    tape = {i + 1: c for i, c in enumerate(w)}; pos = 1; last = None; nt = 0
    for t in range(200000):
        if region.in_closed(closed, q, tape, pos): return 'S', None, nt
        tr = T[q, tape.get(pos, 0)]
        if tr is None: return 'H', None, nt
        b, d, q = tr; tape[pos] = b
        if last is not None and d != last: nt += 1
        last = d; pos += d
        if pos == 0:
            hi = max(list(tape) + [0])
            return 'R', tuple(region.trim([tape.get(i, 0) for i in range(1, hi + 1)])), nt
        if pos > len(w) + 80: return 'F', None, nt
    return '?', None, nt
words = {()}; todo = [()]
while todo:
    w = todo.pop()
    for q in qin:
        k, w2, nt = run(q, w)
        if k == 'R' and len(w2) <= G and w2 not in words:
            words.add(w2); todo.append(w2)
pad = lambda s: '^' * (K - 1) + s + '$'
facs = {pad(''.join(map(str, w)))[i:i + K] for w in words for i in range(len(pad(''.join(map(str, w)))) - K + 1)}
inlang = lambda s: all(pad(s)[i:i + K] in facs for i in range(len(pad(s)) - K + 1))
res = Counter(); mt = {}
for L in range(Tl + 1):
    for bits in itertools.product('01', repeat=L):
        s = ''.join(bits)
        if (s and s[-1] == '0') or not inlang(s): continue
        res['words'] += 1
        for q in qin:
            k, w2, nt = run(q, tuple(map(int, s)))
            mt[L] = max(mt.get(L, 0), nt)
            if k == 'R':
                res['ok' if inlang(''.join(map(str, w2))) else 'out'] += 1
            else: res[k] += 1
print(m, 'K=%d factors=%d' % (K, len(facs)), dict(res), 'turns', [mt.get(L, 0) for L in range(Tl + 1)])
