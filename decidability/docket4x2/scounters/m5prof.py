"""M5: the number of D calls starting at each depth during one D visit. usage: m5prof.py WORD"""
import sys, collections
sys.setrecursionlimit(100000)
from m5v import strip, hd, F
c = collections.Counter()
def D(w, d):
    w = strip(w); c[d] += 1
    a, w1 = hd(w)
    if a == 0:
        b, w2 = hd(w1)
        if not w1 or b == 0: return ('H', None)
        x, w3 = hd(w2)
        if x == 0: return ('C', strip((1, 1, 1) + w3))
        r, u = D(w3, d + 3)
        return (r, None) if r == 'H' else (F[r], strip((1, 1, 1) + u))
    b, w2 = hd(w1)
    if b == 0: return ('B', strip((0, 1) + w2))
    r, u = D(w2, d + 2)
    if r == 'H': return r, None
    if r == 'B': return 'B', strip((0, 1) + u)
    r2, u2 = D((1,) + u, d + 1)
    return (r2, None) if r2 == 'H' else (F[r2], strip((1,) + u2))
w = tuple(int(x) for x in sys.argv[1])
r = D(w, 0)
print(r[0], len(w), '->', len(r[1]) if r[1] else '-')
print(' '.join('%d:%d' % (d, c[d]) for d in sorted(c)))
