#!/usr/bin/env python3
"""turns.py MACHINE SIDE [-n N]: the most direction changes in one excursion, per word length (kinv language)."""
import sys, os, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'steppot2'))
import ret, region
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
def turns(q, w):
    tape = {i + 1: c for i, c in enumerate(w)}; pos = 1; last = None; nt = 0
    for t in range(200000):
        if region.in_closed(closed, q, tape, pos): return nt, 'S'
        tr = T[q, tape.get(pos, 0)]
        if tr is None: return nt, 'H'
        b, d, q = tr; tape[pos] = b; pos += d
        if last is not None and d != last: nt += 1
        last = d
        if pos == 0: return nt, 'R'
    return nt, '?'
out = []
for L in range(n + 1):
    best = 0
    for bits in itertools.product('01', repeat=L):
        s = ''.join(bits)
        if (s and s[-1] == '0') or not inlang(s): continue
        for q in qin:
            nt, k = turns(q, tuple(map(int, s)))
            best = max(best, nt)
    out.append(best)
print(m, out)
