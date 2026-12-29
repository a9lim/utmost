import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw, firstdiff
from collections import Counter
random.seed(int(sys.argv[1]))
cnt = Counter(); rec = []
for t in range(int(sys.argv[2])):
    n = int(sys.argv[3])
    L = [random.randint(0, 1) for _ in range(random.randint(1, n))]
    R = [random.randint(0, 1) for _ in range(random.randint(0, n))]
    ps = []
    while True:
        G, nb = split(L)
        if G is None: break
        m = cycle23(L, R)
        if m[0] != 'A': break
        G2, nb2 = split(m[1])
        if G2 is None or nb2 != nb: break
        a, ha = absw(L, R); b, hb = absw(m[1], m[2])
        p = firstdiff(a, b)[0]
        ps.append((p, len(a), ha))
        L, R = m[1], m[2]
    if ps:
        p0, N0, h0 = ps[0]
        maxp = max(p for p, N, h in ps); maxN = max(N for p, N, h in ps)
        cnt['p_rise %d' % min(maxp - p0, 9)] += 1
        rec.append((maxN - N0, N0, h0, len(ps)))
print(sorted(cnt.items()))
rec.sort(reverse=True)
print(rec[:10])
