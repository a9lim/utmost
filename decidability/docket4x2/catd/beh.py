"""behaviours of words as seen from above: Beh_c(u) = the responses of u to every query sequence of up
to c left-entered states (each query a visit on what the previous ones left; a response the state it
comes back in, H, E/escape, or ? past the step budget). Count distinct behaviours over the words of
length n (in the tail language), and in all, n = 1..N."""
import sys, itertools
from vp import *
spec, side, c, N = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
dfa = eval(sys.argv[5]) if len(sys.argv) > 5 else ((0, 1), (1, 1)); R = set(eval(sys.argv[6])) if len(sys.argv) > 6 else {0, 1}
T, m, lent = mach(spec, side)
def cls(w):
    l = 0
    for x in reversed(w): l = dfa[l][x]
    return l
def beh(u):
    out = []
    def rec(w, depth, prefix):
        if depth == c: return
        for q in lent:
            r = visit(T, q, w, steps=50000)
            out.append((prefix + (q,), r[0]))
            if isinstance(r[0], int): rec(r[1], depth + 1, prefix + (q, r[0]))
    rec(u, 0, ())
    return tuple(out)
allb = set()
for n in range(0, N + 1):
    bs = set()
    for u in itertools.product((0, 1), repeat=n):
        if n and (u[-1] == 0 or cls(u) not in R): continue
        bs.add(beh(norm(u)))
    allb |= bs
    print(n, len(bs), len(allb), flush=True)
