"""growth congruence: u ~ v iff for every top e of up to d cells, sig(e u) == sig(e v), sig(w) = for
each left-entered q the (return state or H/E, growth); over words u of the tail language (DFA) of
length n, the number of classes, n = 1..N"""
import sys, itertools
from vp import *
spec, side, d, N = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
dfa = eval(sys.argv[5]) if len(sys.argv) > 5 else ((0, 1), (1, 1)); R = set(eval(sys.argv[6])) if len(sys.argv) > 6 else {0, 1}
T, m, lent = mach(spec, side)
def cls(w):
    l = 0
    for x in reversed(w): l = dfa[l][x]
    return l
memo = {}
def sig(w):
    w = norm(w)
    if w in memo: return memo[w]
    if cls(w) not in R: s = 'dead'
    else:
        s = []
        for q in lent:
            r = visit(T, q, w, steps=50000)
            s.append((r[0], len(r[1]) - len(w)) if isinstance(r[0], int) else r[0])
        s = tuple(s)
    memo[w] = s
    return s
E = [e for k in range(d + 1) for e in itertools.product((0, 1), repeat=k)]
allrows = set()
for n in range(1, N + 1):
    rows = set()
    for u in itertools.product((0, 1), repeat=n):
        if u[-1] == 0 or cls(u) not in R: continue
        rows.add(tuple(sig(e + u) for e in E))
    allrows |= rows
    print(n, len(rows), len(allrows), flush=True)
