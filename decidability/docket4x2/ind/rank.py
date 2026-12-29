import sys
from vis import *
from surv import D as DF
spec, side, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
dfa, R = DF[(spec, side)]; R = set(R); M = mach(spec, side)
def v(w): return sum(x << i for i, x in enumerate(w))
allw = []
for L in range(0, n + 6): allw += wordsR(L, dfa, R)
vals = sorted(v(w) for w in allw); rk = {x: i for i, x in enumerate(vals)}
for q in M[2]:
    out = []
    for L in range(1, n + 1):
        for u in wordsR(L, dfa, R):
            r, w = visit(M, q, u)
            out.append((rk[v(u)], S[r] if isinstance(r, int) else r, rk.get(v(w)) if w is not None else None))
    out.sort()
    print(S[q], ' '.join('%d>%s%s' % (a, b, '' if c is None else c) for a, b, c in out[:80]))
