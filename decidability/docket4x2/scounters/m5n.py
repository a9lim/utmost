"""M5: rank shifts N(w) = rank_S(D w) - rank_S(w) by token form (a = 1, b = 01, near first)."""
import sys, itertools, collections
from m5v import D
def val(w): return sum(b << i for i, b in enumerate(w))
N = int(sys.argv[1])
Sv = [v for v in range(1, 1 << (N + 8)) if '00' not in bin(v)[2:]]
rank = {v: i + 1 for i, v in enumerate(Sv)}
def tok(w):
    s = ''.join(map(str, w)); return s.replace('01', 'b').replace('1', 'a')
def untok(t): return tuple(int(c) for c in t.replace('a', '1').replace('b', '01'))
def Nshift(w):
    r, u = D(w)
    if r == 'H': return None
    return r, rank[val(u)] - rank[val(w)]
# families: D(b a w) vs D(w)
rel = collections.Counter()
for n in range(1, N + 1):
    for t in itertools.product('ab', repeat=n):
        t = ''.join(t)
        w = untok(t)
        if len(w) > N: continue
        x = Nshift(untok('ba' + t))
        y = Nshift(w)
        rel[('ba.', x, y)] += 1
for k, c in sorted(rel.items(), key=lambda kv: -kv[1])[:30]: print(k, c)
