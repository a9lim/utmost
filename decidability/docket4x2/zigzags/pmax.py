import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw, firstdiff
from growth import gen
from mfut import fmt
random.seed(int(sys.argv[1])); worst = {}
for t in range(int(sys.argv[2])):
    n = random.randint(3, int(sys.argv[3]))
    g = gen if random.random() < 0.5 else (lambda k: [random.randint(0, 1) for _ in range(k)])
    L = g(random.randint(1, n)) + [1, 1]; R = g(random.randint(0, n))
    a0 = None
    while True:
        G, nb = split(L)
        if G is None: break
        m = cycle23(L, R)
        if m[0] != 'A': break
        G2, nb2 = split(m[1])
        if G2 is None or nb2 != nb: break
        a, ha = absw(L, R); b, hb = absw(m[1], m[2])
        if a0 is None: a0 = (a, ha)
        p = firstdiff(a, b)[0]
        for nm, val in (('p-N0', p - len(a0[0])), ('p-h0', p - a0[1]), ('h-N0', hb - len(a0[0]))):
            if nm not in worst or val > worst[nm][0]: worst[nm] = (val, fmt(*a0))
        L, R = m[1], m[2]
print(worst)
