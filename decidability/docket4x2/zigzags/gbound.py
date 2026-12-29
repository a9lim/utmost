import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw
from lp6 import cnt_sub
from growth import gen
cands = {
 'Z/2': lambda w: w.count(0) / 2,
 '#00': lambda w: cnt_sub(w, [0, 0]),
 '#00/2': lambda w: cnt_sub(w, [0, 0]) / 2,
 '#000': lambda w: cnt_sub(w, [0, 0, 0]),
 'N/2': lambda w: len(w) / 2,
}
random.seed(int(sys.argv[1])); worst = {k: (-99, None) for k in cands}
for t in range(int(sys.argv[2])):
    n = random.randint(2, int(sys.argv[3]))
    g = gen if random.random() < 0.5 else (lambda n: [random.randint(0, 1) for _ in range(n)])
    L = g(random.randint(1, n)); R = g(random.randint(0, n))
    st = None
    while True:
        G, nb = split(L)
        if G is None: break
        a, ha = absw(L, R)
        if st is None or st[0] != nb: st = (nb, a, ha)
        for k, f in cands.items():
            ex = len(a) - len(st[1]) - f(st[1])
            if ex > worst[k][0]: worst[k] = (ex, ''.join(map(str, st[1][:st[2]])) + '[0]' + ''.join(map(str, st[1][st[2]+1:])))
        m = cycle23(L, R)
        if m[0] != 'A': break
        L, R = m[1], m[2]
for k in cands: print(k, worst[k])
