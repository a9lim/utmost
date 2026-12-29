"""M5: the arguments of D calls that start at or past the original word's last cell, over every
no-00 word to N cells (calls tracked by absolute depth). Counts the distinct arguments and the
calls that start past the original end."""
import sys, collections
sys.setrecursionlimit(100000)
from m5v import strip, hd, F
from m5bad import no00, runs
seen = collections.Counter()
def D(w, d, n):
    w = strip(w)
    if d >= n - 1: seen[(d - (n - 1), w)] += 1
    a, w1 = hd(w)
    if a == 0:
        b, w2 = hd(w1)
        if not w1 or b == 0: return ('H', None)
        c, w3 = hd(w2)
        if c == 0: return ('C', strip((1, 1, 1) + w3))
        r, u = D(w3, d + 3, n)
        return (r, None) if r == 'H' else (F[r], strip((1, 1, 1) + u))
    b, w2 = hd(w1)
    if b == 0: return ('B', strip((0, 1) + w2))
    r, u = D(w2, d + 2, n)
    if r == 'H': return r, None
    if r == 'B': return 'B', strip((0, 1) + u)
    r2, u2 = D((1,) + u, d + 1, n)
    return (r2, None) if r2 == 'H' else (F[r2], strip((1,) + u2))
N = int(sys.argv[1])
for n in range(1, N + 1):
    for w in no00(n): D(w, 0, n)
by = collections.Counter()
for (off, w), c in seen.items(): by[w] += c
print('distinct arguments of calls at or past the last original cell:', len(by))
for w, c in by.most_common(40): print('  ', ''.join(map(str, w)) or '()', c)
