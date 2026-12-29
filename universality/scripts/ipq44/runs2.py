"""Tail of the longest-run distribution: determined windows vs random."""
import sys, random
from collections import Counter
from sim import parse
from window import realize, turn
prog = parse(sys.argv[1]); n0 = int(sys.argv[2]); chains = int(sys.argv[3])
N = len(prog); rng = random.Random(int(sys.argv[4]))
def longest(w, b):
    best = cur = 0
    for x in w:
        cur = cur + 1 if x == b else 0; best = max(best, cur)
    return best
cd = Counter(); cr = Counter(); cd1 = Counter(); cr1 = Counter(); tot = 0
for c in range(chains):
    phi = rng.randrange(N); n = n0
    p = sum(1 for k in range(n) if prog[(phi + k) % N] == 0)
    q = realize(prog, phi, n, [rng.randint(0, 1) for _ in range(p)])
    for i in range(3):
        phi2, q, n2, w = turn(prog, phi, q, n)
        if i >= 1:
            r = [rng.randint(0, 1) for _ in w]
            cd[longest(w, 0)] += 1; cr[longest(r, 0)] += 1
            cd1[longest(w, 1)] += 1; cr1[longest(r, 1)] += 1; tot += len(w)
        phi, n = phi2, n2
def tail(c, t): return sum(v for k, v in c.items() if k >= t)
print('windows', sum(cd.values()), 'reads', tot)
for t in (10, 12, 14, 16):
    print('0-run >= %2d: determined %4d random %4d   1-run: determined %4d random %4d' % (t, tail(cd, t), tail(cr, t), tail(cd1, t), tail(cr1, t)))
