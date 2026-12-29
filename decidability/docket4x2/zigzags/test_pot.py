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
def transitions(N=20000, n=12, seed=1):
    random.seed(seed)
    for t in range(N):
        L = [random.randint(0, 1) for _ in range(random.randint(1, n))]
        R = [random.randint(0, 1) for _ in range(random.randint(0, n))]
        while True:
            G, nb = split(L)
            if G is None: break
            m = cycle23(L, R)
            if m[0] != 'A': break
            G2, nb2 = split(m[1])
            if G2 is not None and nb2 == nb:
                yield (L, R, m)
            L, R = m[1], m[2]
def test(pot, N=20000, n=12, show=10):
    cnt = Counter(); ex = {}
    for L, R, m in transitions(N, n):
        d = pot(m[1], m[2]) - pot(L, R)
        cnt['up' if d > 0 else 'tie' if d == 0 else 'down'] += 1
        if d > 0:
            k = ' '.join(m[-1]); cnt[k] += 1
            G, _ = split(L); G2, _ = split(m[1])
            e = (G, gaps(R), G2, gaps(m[2]))
            if k not in ex or len(str(ex[k])) > len(str(e)): ex[k] = e
    for k, v in cnt.most_common(show): print('  ', v, k, ex.get(k, ''))
