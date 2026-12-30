#!/usr/bin/env python3
"""blocks63.py: #63's excursions on (1|011)* words written as blocks a = 1, b = 011."""
import sys, os, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'steppot2'))
import ret, region
m = '1LA1LB_0LC---_1LA0RD_0RC1RC'
T = region.parse(m)
def toblocks(w):
    s = ''.join(map(str, w)); out = ''
    while s:
        if s.startswith('011'): out += 'b'; s = s[3:]
        elif s.startswith('1'): out += 'a'; s = s[1:]
        else: return out + '|' + s
    return out
n = int(sys.argv[1]) if len(sys.argv) > 1 else 5
for L in range(n + 1):
    for bl in itertools.product('ab', repeat=L):
        w = tuple(int(c) for c in ''.join('1' if x == 'a' else '011' for x in bl))
        row = []
        for q in (2, 3):
            kind, q2, w2, t, mx = region.excursion(T, q, w, 100000, len(w) + 200)
            row.append('%s->%s %s%s t=%d' % ('ABCD'[q], kind, 'ABCD'[q2] if kind == 'exit' else '', toblocks(w2) if w2 is not None else '', t))
        print('%-8s' % (''.join(bl) or '-'), ' | '.join(row))
