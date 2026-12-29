"""for cells making two or more sub-visits: the growth of the first against that of the later ones,
over every tail word up to N (by the given DFA)"""
import sys, itertools, collections
from vp import *
spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
dfa = eval(sys.argv[4]) if len(sys.argv) > 4 else ((0, 1), (1, 1)); R = set(eval(sys.argv[5])) if len(sys.argv) > 5 else {0, 1}
T, m, lent = mach(spec, side)
def cls(w):
    l = 0
    for x in reversed(w): l = dfa[l][x]
    return l
c = collections.Counter(); ex = {}
for n in range(1, N + 1):
    for u in itertools.product((0, 1), repeat=n):
        if u[-1] == 0 or cls(u) not in R: continue
        for q in lent:
            r = visit(T, q, u, steps=50000, subs=True)
            sv = r[2]
            if len(sv) >= 2:
                gs = tuple(len(s[3]) - len(s[1]) if isinstance(s[2], int) else s[2] for s in sv)
                key = (S[q], u[0], S[sv[0][0]], S[sv[1][0]], gs[0], gs[1])
                c[key] += 1; ex.setdefault(key, w2s(u))
for k in sorted(c, key=str): print(k, c[k], ex[k])
