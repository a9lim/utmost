"""Balanced defects: swap an adjacent 01 <-> 10 in a window (same length,
same weight, so n' is unchanged) and count how much of the next window
changes.  Gemini's suggestion (thread ipq44-core): such a swap avoids the
dislocation of a single flip."""
import sys, random
from sim import parse
from window import realize, turn, window
prog = parse(sys.argv[1]); n = int(sys.argv[2]); trials = int(sys.argv[3])
pat = sys.argv[4] if len(sys.argv) > 4 else None
N = len(prog); rng = random.Random(8); res = []
for _ in range(trials):
    phi = 0 if pat else rng.randrange(N)
    p = sum(1 for k in range(n) if prog[(phi + k) % N] == 0)
    w = [int(pat[i % len(pat)]) for i in range(p)] if pat else [rng.randint(0, 1) for _ in range(p)]
    idx = [i for i in range(p - 1) if w[i] != w[i + 1]]
    i = rng.choice(idx)
    w2 = list(w); w2[i], w2[i + 1] = w2[i + 1], w2[i]
    nxt = []
    for ww in (w, w2):
        q = realize(prog, phi, n, ww)
        ph1, q1, n1, _ = turn(prog, phi, q, n)
        nxt.append(window(prog, ph1, q1, n1))
    L = min(map(len, nxt))
    res.append(sum(nxt[0][k] != nxt[1][k] for k in range(L)) / L)
res.sort()
print('changed fraction: min %.3f median %.3f max %.3f, exact zeros %d of %d' % (res[0], res[len(res) // 2], res[-1], sum(r == 0 for r in res), len(res)))
