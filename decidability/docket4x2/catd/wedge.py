"""real later sub-visit edges (a cell's second or later sub-visit, word w' below, parent word u) over
tail words up to N: for weights a*1s + b*0s + pair-count weights (DFA3 patterns: cell x on top of a rest
starting with y, or on blank), the most mu(w') - mu(u), and how many edges fall strictly"""
import sys, itertools, collections
from vp import *
spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
dfa = eval(sys.argv[4]) if len(sys.argv) > 4 else ((0, 1), (1, 1)); R = set(eval(sys.argv[5])) if len(sys.argv) > 5 else {0, 1}
T, m, lent = mach(spec, side)
def cls(w):
    l = 0
    for x in reversed(w): l = dfa[l][x]
    return l
edges = []
for n in range(1, N + 1):
    for u in itertools.product((0, 1), repeat=n):
        if u[-1] == 0 or cls(u) not in R: continue
        for q in lent:
            r = visit(T, q, u, steps=50000, subs=True)
            for j, s in enumerate(r[2]):
                if j: edges.append((u, s[1]))
print(len(edges), 'later edges')
# pattern weights: wt[(below, x)] below in {'$', 0, 1}
pats = [('$', 1), (0, 0), (0, 1), (1, 0), (1, 1)]
def mu(w, co):
    w = norm(w); s = 0
    for i, x in enumerate(w):
        below = w[i + 1] if i + 1 < len(w) else '$'
        s += co.get((below, x), 0)
    return s
res = []
for co in itertools.product((0, 1, 2), repeat=5):
    if not any(co): continue
    c = dict(zip(pats, co))
    worst = max(mu(w, c) - mu(u, c) for u, w in edges)
    strict = sum(1 for u, w in edges if mu(w, c) < mu(u, c))
    res.append((worst, -strict, co))
res.sort()
for r in res[:12]: print('worst', r[0], 'strict', -r[1], 'of', len(edges), dict(zip(['1$', '00', '10', '01', '11'], r[2])))
