import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw
from growth import gen
from mfut import fmt
from collections import Counter
random.seed(int(sys.argv[1])); c = Counter(); KW = int(sys.argv[4])
for t in range(int(sys.argv[2])):
    n = random.randint(3, int(sys.argv[3]))
    g = gen if random.random() < 0.5 else (lambda k: [random.randint(0, 1) for _ in range(k)])
    L = g(random.randint(1, n)) + [1, 1]; R = g(random.randint(0, n))
    E0 = None; bar = None
    while True:
        G, nb = split(L)
        if G is None: break
        w, h = absw(L, R)
        if bar != nb: bar = nb; E0 = len(w)
        if h < E0 and len(w) > E0:
            win = ''.join(map(str, w[max(0, E0 - KW):E0]))
            hpos = h - (E0 - KW)
            if 0 <= hpos < KW: win = win[:hpos] + '[' + win[hpos] + ']' + win[hpos + 1:]
            else: win = '<' + win
            c[(win, ''.join(map(str, w[E0:])))] += 1
        m = cycle23(L, R)
        if m[0] != 'A': break
        L, R = m[1], m[2]
for k, v in sorted(c.items(), key=lambda x: (len(x[0][1]), x[0])): print(v, k)
