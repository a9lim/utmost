import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from gaps import gaps
from lp2 import split
from collections import Counter
def zo(L, R):
    G, nb = split(L); gr = gaps(R)
    return sum(G) + sum(gr), len(G) + len(gr), sum(G), len(G), sum(gr), len(gr)
cnt = Counter(); ex = {}
random.seed(7)
mx = Counter()
for t in range(20000):
    n = 14
    L = [random.randint(0, 1) for _ in range(random.randint(1, n))]
    R = [random.randint(0, 1) for _ in range(random.randint(0, n))]
    while True:
        G, nb = split(L)
        if G is None: break
        m = cycle23(L, R)
        if m[0] != 'A': break
        G2, nb2 = split(m[1])
        if G2 is not None and nb2 == nb:
            a = zo(L, R); b = zo(m[1], m[2])
            cnt['dZ %+d' % (b[0] - a[0])] += 1
            cnt['dRones %+d' % (b[5] - a[5])] += 1
            if b[0] > a[0]:
                k = ' '.join(m[-1]); e = (G, gaps(R), G2, gaps(m[2]))
                if k not in ex or len(str(ex[k])) > len(str(e)): ex[k] = e
                cnt[k] += 1
        L, R = m[1], m[2]
for k, v in sorted(cnt.items(), key=lambda x: -x[1])[:30]: print(v, k, ex.get(k, ''))
