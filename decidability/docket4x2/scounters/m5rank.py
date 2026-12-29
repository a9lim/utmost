"""M5's D in S-rank terms (4x2-scounters.md section 4): rank(D w) - rank(w), by return type."""
import sys, itertools, collections
from m5v import D
def val(w): return sum(b << i for i, b in enumerate(w))
def isS(v):
    s = bin(v)[2:]
    return v > 0 and '00' not in s
N = int(sys.argv[1])
Svals = [v for v in range(1, 1 << (N + 8)) if isS(v)]
rank = {v: i + 1 for i, v in enumerate(Svals)}
cnt = collections.Counter(); ex = {}
for n in range(1, N + 1):
    for w in itertools.product((0, 1), repeat=n):
        if w[-1] == 0 or '00' in ''.join(map(str, w)): continue
        r, u = D(w)
        if r == 'H': cnt[('H', w[0])] += 1; continue
        d = rank[val(u)] - rank[val(w)]
        cnt[(r, w[0], d)] += 1
        ex.setdefault((r, w[0], d), ''.join(map(str, w)))
for k in sorted(cnt, key=str): print(k, cnt[k], ex.get(k, ''))
