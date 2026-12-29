import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw, firstdiff
from showph import show
random.seed(int(sys.argv[1])); best = (0, None)
for t in range(int(sys.argv[2])):
    n = int(sys.argv[3])
    L = [random.randint(0, 1) for _ in range(random.randint(1, n))]
    R = [random.randint(0, 1) for _ in range(random.randint(0, n))]
    L0, R0 = None, None; ps = []
    while True:
        G, nb = split(L)
        if G is None: break
        m = cycle23(L, R)
        if m[0] != 'A': break
        G2, nb2 = split(m[1])
        if G2 is None or nb2 != nb: break
        if L0 is None: L0, R0 = L, R
        a, ha = absw(L, R); b, hb = absw(m[1], m[2])
        ps.append(firstdiff(a, b)[0])
        L, R = m[1], m[2]
    if ps:
        rise = max(ps) - ps[0]
        # total rightward movement
        mv = sum(max(0, y - x) for x, y in zip(ps, ps[1:]))
        if mv > best[0]: best = (mv, (L0, R0), ps)
print(best[0], best[2])
show(*best[1])
