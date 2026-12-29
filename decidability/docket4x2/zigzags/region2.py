import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from gaps import gaps
from lp2 import split
from region import region
from collections import Counter
cnt = Counter(); ex = {}
random.seed(7)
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
            d = region(m[1], m[2])[1] - region(L, R)[1]
            cnt[d] += 1
            if d > 0:
                k = ' '.join(m[-1]); 
                e = (G, gaps(R), G2, gaps(m[2]))
                if k not in ex or len(str(ex[k])) > len(str(e)): ex[k] = e
                cnt[k] += 1
        L, R = m[1], m[2]
for k, v in cnt.most_common(20): print(v, k, ex.get(k, ''))
