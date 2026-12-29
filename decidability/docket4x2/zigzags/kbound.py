import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw
from fuel import wgaps
from growth import gen
from mfut import fmt
from collections import Counter
random.seed(int(sys.argv[1])); cnt = Counter(); ex = {}
for t in range(int(sys.argv[2])):
    n = random.randint(3, int(sys.argv[3]))
    g = gen if random.random() < 0.5 else (lambda n: [random.randint(0, 1) for _ in range(n)])
    L = g(random.randint(1, n)) + [1, 1]; R = g(random.randint(0, n))
    while True:
        G, nb = split(L)
        if G is None: break
        m = cycle23(L, R)
        if m[0] != 'A': break
        G2, nb2 = split(m[1])
        if G2 is None or nb2 != nb: break
        a, ha = absw(L, R); b, hb = absw(m[1], m[2])
        sa, sb = wgaps(a), wgaps(b)
        i = 0
        while i < len(sa) and i < len(sb) and sa[i] == sb[i]: i += 1
        # first diff gap index i: sb[i] < sa[i] (or sa ended)
        dec = (sa[i] - sb[i]) if i < len(sa) and i < len(sb) else None
        dK = len(sb) - len(sa)
        key = (dK, dec)
        cnt[key] += 1
        if key not in ex or len(ex[key]) > len(fmt(a, ha)): ex[key] = fmt(a, ha) + ' -> ' + fmt(b, hb)
        L, R = m[1], m[2]
for k, v in sorted(cnt.items(), key=lambda x: (x[0][0], x[0][1] if x[0][1] is not None else -1)): print(k, v, ex[k])
