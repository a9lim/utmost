"""real weight change of whole visits, by (state, return), over tail words of each length"""
import sys, itertools, collections
from vp import *
spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
co = eval(sys.argv[4])  # dict (below, x) -> weight, below in '$',0,1
dfa = eval(sys.argv[5]) if len(sys.argv) > 5 else ((0, 1), (1, 1)); R = set(eval(sys.argv[6])) if len(sys.argv) > 6 else {0, 1}
T, m, lent = mach(spec, side)
def cls(w):
    l = 0
    for x in reversed(w): l = dfa[l][x]
    return l
def mu(w):
    w = norm(w); return sum(co.get((w[i + 1] if i + 1 < len(w) else '$', x), 0) for i, x in enumerate(w))
for n in range(1, N + 1):
    best = collections.defaultdict(lambda: -99)
    for u in itertools.product((0, 1), repeat=n):
        if u[-1] == 0 or cls(u) not in R: continue
        for q in lent:
            r = visit(T, q, u, steps=50000)
            if isinstance(r[0], int): best[(S[q], S[r[0]])] = max(best[(S[q], S[r[0]])], mu(r[1]) - mu(u))
    print(n, dict(sorted(best.items())))
