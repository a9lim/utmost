#!/usr/bin/env python3
"""closgraph.py MACHINE SIDE [-M MAXLEN] [-blocks]: the closure words and the excursion edges among them."""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'steppot2'))
import ret, region
from probe import exc
a = sys.argv[1:]; m = a.pop(0); side = a.pop(0); M = int(a[a.index('-M') + 1]) if '-M' in a else 14
if side == 'L': m = ret.reflect_machine(m)
T = region.parse(m); closed = ret.closed_for(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})
def blk(w):
    s = ''.join(map(str, w))
    if '-blocks' not in a: return s or '-'
    out = ''
    while s:
        if s.startswith('011'): out += 'b'; s = s[3:]
        elif s.startswith('1'): out += 'a'; s = s[1:]
        else: return out + '|' + s
    return out or '-'
words = {(): 0}; todo = [()]; edges = {}
while todo:
    w = todo.pop()
    for q in qin:
        kind, q2, w2, t, ov, fr = exc(T, q, w, 200000, len(w) + 80, closed)
        edges[w, q] = (kind, q2, w2, t, ov)
        if kind == 'exit' and len(w2) <= M and w2 not in words:
            words[w2] = 1; todo.append(w2)
for w in sorted(words, key=lambda w: (len(w), w)):
    row = []
    for q in qin:
        kind, q2, w2, t, ov = edges[w, q]
        row.append('%s:%s' % ('ABCD'[q], ('%s %s' % ('ABCD'[q2], blk(w2))) if kind == 'exit' else kind))
    print('%-16s' % blk(w), '  '.join(row))
