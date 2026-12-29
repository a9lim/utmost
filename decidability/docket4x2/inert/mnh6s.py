import sys, itertools
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'h6s'))
import gm
L = int(sys.argv[1]); N = int(sys.argv[2]); mode = sys.argv[3]
def o(W):
    r = gm.F(W)
    if r in ('H', 'I'): return r
    return r[1]
C = [c for l in range(0, L+1) for c in itertools.product(range(3), repeat=l)]
for n in range(0, N+1):
    sig = {}
    for W in itertools.product(range(3), repeat=n):
        s = tuple(o(W + y) for y in C) if mode == 'pre' else tuple(o(y + W) for y in C)
        sig.setdefault(s, []).append(W)
    print(n, len(sig), flush=True)
