import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw
from growth import gen
from mfut import fmt
from collections import Counter
random.seed(int(sys.argv[1])); c = Counter(); ex = {}
for t in range(int(sys.argv[2])):
    n = random.randint(3, int(sys.argv[3]))
    g = gen if random.random() < 0.5 else (lambda k: [random.randint(0, 1) for _ in range(k)])
    L = g(random.randint(1, n)) + [1, 1]; R = g(random.randint(0, n))
    E0 = None; bar = None
    while True:
        G, nb = split(L)
        if G is None: break
        w, h = absw(L, R)
        if bar != nb: bar = nb; E0 = len(w)   # region end at phase start (w from this barrier)
        if h >= E0:
            # maximal b with w[b:h] a suffix of (010)^inf aligned to end at h
            pat = [0, 1, 0]
            b = h
            while b - 1 >= 0 and w[b - 1] == pat[(b - 1 - h) % 3]: b -= 1
            k = ('b-E0', b - E0, 'tail', tuple(w[h + 1:]))
            c[k] += 1
            if k not in ex: ex[k] = fmt(w, h) + '  E0=%d' % E0
        m = cycle23(L, R)
        if m[0] != 'A': break
        L, R = m[1], m[2]
for k, v in sorted(c.items(), key=str): print(v, k, ex[k])
