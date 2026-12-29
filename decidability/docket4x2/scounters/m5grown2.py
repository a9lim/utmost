"""M5: for D calls starting at depth e >= n - k (n the original word's length), the longest
argument and the number of distinct arguments, over every no-00 word of n cells.
usage: m5grown2.py N0 N1 K"""
import sys, collections
sys.setrecursionlimit(100000)
from m5v import strip, hd, F
from m5bad import no00
def D(w, d, n, K, acc):
    w = strip(w)
    off = d - (n - K)
    if off >= 0:
        acc.add((off, w))
    a, w1 = hd(w)
    if a == 0:
        b, w2 = hd(w1)
        if not w1 or b == 0: return ('H', None)
        c, w3 = hd(w2)
        if c == 0: return ('C', strip((1, 1, 1) + w3))
        r, u = D(w3, d + 3, n, K, acc)
        return (r, None) if r == 'H' else (F[r], strip((1, 1, 1) + u))
    b, w2 = hd(w1)
    if b == 0: return ('B', strip((0, 1) + w2))
    r, u = D(w2, d + 2, n, K, acc)
    if r == 'H': return r, None
    if r == 'B': return 'B', strip((0, 1) + u)
    r2, u2 = D((1,) + u, d + 1, n, K, acc)
    return (r2, None) if r2 == 'H' else (F[r2], strip((1,) + u2))
N0, N1, K = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
for n in range(N0, N1 + 1):
    acc = set()
    for w in no00(n): D(w, 0, n, K, acc)
    args = collections.defaultdict(set)
    for off, w in acc: args[off].add(w)
    # longest argument measured past the original end: len(w) - (K - off) = far end - n
    over = max(len(w) - (K - off) for off, w in acc)
    print('n', n, 'K', K, 'distinct', len({w for _, w in acc}), 'most cells past the original end at a call start:', over,
          ' longest arg', max(len(w) for _, w in acc))
