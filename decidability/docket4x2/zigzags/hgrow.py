import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw, firstdiff
from growth import gen
from mfut import fmt
from collections import Counter
random.seed(int(sys.argv[1])); cnt = Counter(); worst = None
for t in range(int(sys.argv[2])):
    n = random.randint(3, int(sys.argv[3]))
    g = gen if random.random() < 0.5 else (lambda n: [random.randint(0, 1) for _ in range(n)])
    L = g(random.randint(1, n)) + [1, 1]; R = g(random.randint(0, n))
    prev = None; L0, R0 = L, R
    while True:
        G, nb = split(L)
        if G is None: break
        m = cycle23(L, R)
        if m[0] != 'A': break
        G2, nb2 = split(m[1])
        if G2 is None or nb2 != nb: break
        a, ha = absw(L, R); b, hb = absw(m[1], m[2])
        if len(b) > len(a):
            p = firstdiff(a, b)[0]
            if prev is not None:
                d = prev - p
                cnt[min(d, 5) if d >= 0 else 'up%d' % min(-d, 9)] += 1
                if d < 2 and (worst is None or d < worst[0]): worst = (d, L0, R0)
            prev = p
        L, R = m[1], m[2]
print(sorted(cnt.items(), key=str))
if worst:
    from showph import show
    print(worst[0]); show(worst[1], worst[2], 40)
