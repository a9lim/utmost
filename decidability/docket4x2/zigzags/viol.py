import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from gaps import gaps
from lp2 import split
from sig import strip_inert
from collections import Counter
def phi(L, R):
    G, nb = split(L)
    Gs, k = strip_inert(G)
    gr = gaps(R)
    return sum(Gs) + sum(gr)
random.seed(1)
cnt = Counter(); ex = {}
for t in range(20000):
    n = 12
    L = [random.randint(0, 1) for _ in range(random.randint(1, n))]
    R = [random.randint(0, 1) for _ in range(random.randint(0, n))]
    while True:
        G, nb = split(L)
        if G is None: break
        m = cycle23(L, R)
        if m[0] != 'A': break
        G2, nb2 = split(m[1])
        if G2 is not None and nb2 == nb:
            d = phi(m[1], m[2]) - phi(L, R)
            k2 = ' '.join(m[-1])
            cnt[(d if d < 2 else '2+')] += 1
            if d > 0:
                cnt[k2] += 1
                if k2 not in ex or len(str(ex[k2])) > len(str((G, gaps(R), G2, gaps(m[2])))):
                    ex[k2] = (G, gaps(R), G2, gaps(m[2]))
        L, R = m[1], m[2]
for k, v in cnt.most_common(30):
    print(v, k, ex.get(k, ''))
