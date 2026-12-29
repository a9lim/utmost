# the fresh language F: outputs of growing visits (all states); learn a reverse DFA by Nerode on suffixes
from sim import *
import collections, sys, itertools
spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
M = mach(spec, side)
F = set()
for n in range(0, N+1):
    for u in wordsR(n, ((0,1),(1,1)), {0,1}):
        for q in M[2]:
            r, w, mx = visit(M, q, u)
            if isinstance(r, int) and len(w) > len(u): F.add(w)
print('fresh words', len(F), collections.Counter(len(w) for w in F))
# Nerode on far-end suffixes: two suffixes s, s' equivalent iff for all prefixes v (|v| <= J), v.s in F <=> v.s' in F
J = int(sys.argv[4]); L = int(sys.argv[5])
pre = [v for k in range(J+1) for v in itertools.product((0,1), repeat=k)]
rows = {}
for n in range(1, L+1):
    for s_ in wordsR(n, ((0,1),(1,1)), {0,1}):
        row = tuple((v + s_) in F for v in pre)
        rows.setdefault(row, s_)
print('distinct rows (suffixes up to %d, prefixes up to %d):' % (L, J), len(rows))
