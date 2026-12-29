import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from gaps import gaps
from lp2 import split
from collections import Counter
def strip_inert(G):
    if len(G) >= 1 and G[0] == 1:
        j = 1
        while j < len(G) and G[j] == 2: j += 1
        return [1] + G[j:], j - 1
    return G, 0
def phi(G):
    Gs, k = strip_inert(G)
    return 2 * sum(Gs) + (1 if Gs and Gs[0] == 2 else 0)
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
            d = phi(G2) - phi(G)
            key = ('up' if d > 0 else 'tie' if d == 0 else 'down')
            cnt[key] += 1
            if d >= 0:
                k2 = ' '.join(m[-1])
                cnt[(key, k2)] += 1
                ex.setdefault((key, k2), (G, gaps(R), G2, gaps(m[2])))
        L, R = m[1], m[2]
for k, v in cnt.most_common(40):
    print(v, k, ex.get(k, ''))
