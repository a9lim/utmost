"""the words left by visits that grew (and their suffix closure), counts by length"""
import sys, itertools, collections
from vp import *
spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
dfa = eval(sys.argv[4]) if len(sys.argv) > 4 else ((0, 1), (1, 1)); R = set(eval(sys.argv[5])) if len(sys.argv) > 5 else {0, 1}
T, m, lent = mach(spec, side)
def cls(w):
    l = 0
    for x in reversed(w): l = dfa[l][x]
    return l
I = collections.defaultdict(set); tot = collections.Counter()
for n in range(1, N + 1):
    for u in itertools.product((0, 1), repeat=n):
        if u[-1] == 0 or cls(u) not in R: continue
        tot[n] += 1
        for q in lent:
            r = visit(T, q, u, steps=50000)
            if isinstance(r[0], int) and len(r[1]) > n:
                I[S[q]].add(r[1])
for q in sorted(I):
    c = collections.Counter(len(v) for v in I[q])
    print(q, [(n, c[n], tot[n]) for n in range(1, N + 2)])
    print('   ', [w2s(v) for v in sorted(I[q], key=lambda v: (len(v), v))[:30]])
