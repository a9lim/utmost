#!/usr/bin/env python3
"""nturns.py MACHINE SIDE N [RANDOM MAXLEN]: the most direction changes in one excursion, by word
length (no-00 words), then over random no-00 words (heavy4)."""
import sys, random
sys.path.insert(0, '.')
from probe import reflect, parse, words
m, side, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
if side == 'L': m = reflect(m)
T = parse(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
def turns(q, w):
    tape = {i+1: c for i, c in enumerate(w)}; pos = 1; d0 = None; k = 0
    for t in range(10**6):
        tr = T[q, tape.get(pos, 0)]
        if tr is None: return k
        wr, d, q = tr; tape[pos] = wr
        if d0 is not None and d != d0: k += 1
        d0 = d; pos += d
        if pos == 0: return k
    return -1
res = {}
for w in words(n):
    for q in qin:
        res[len(w)] = max(res.get(len(w), 0), turns(q, w))
print(m, ' '.join('%d:%d' % kv for kv in sorted(res.items())))
if len(sys.argv) > 4:
    random.seed(5); R = int(sys.argv[4]); ML = int(sys.argv[5]); mx = 0
    for i in range(R):
        L = random.randint(1, ML); w = []
        while len(w) < L:
            w += [1] if random.random() < 0.6 else [0, 1]
        for q in qin: mx = max(mx, turns(q, w))
    print('random max turns', mx)
