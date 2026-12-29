"""by far-end window (last j cells): the most growth of a visit over words up to N cells with that
window (in the tail language), and the windows that growing visits leave"""
import sys, itertools, collections
from vp import *
spec, side, j, N = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
dfa = eval(sys.argv[5]) if len(sys.argv) > 5 else ((0, 1), (1, 1)); R = set(eval(sys.argv[6])) if len(sys.argv) > 6 else {0, 1}
T, m, lent = mach(spec, side)
def cls(w):
    l = 0
    for x in reversed(w): l = dfa[l][x]
    return l
def win(w): w = norm(w); return w2s(w[-j:]) if len(w) >= j else '$' + w2s(w)
best = collections.defaultdict(int); after = collections.defaultdict(set)
for n in range(1, N + 1):
    for u in itertools.product((0, 1), repeat=n):
        if u[-1] == 0 or cls(u) not in R: continue
        for q in lent:
            r = visit(T, q, u, steps=50000)
            if isinstance(r[0], int):
                g = len(r[1]) - n
                best[win(u)] = max(best[win(u)], g)
                if g > 0: after[win(u)].add(win(r[1]))
for s in sorted(best, key=lambda s: (len(s), s)):
    print(s, best[s], sorted(after[s]), [best.get(t) for t in sorted(after[s])])
