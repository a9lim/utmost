import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw
from mfut import phase, fmt
from fuel import wgaps
from growth import gen
random.seed(int(sys.argv[1])); rows = []
for t in range(int(sys.argv[2])):
    n = random.randint(3, int(sys.argv[3]))
    g = gen if random.random() < 0.5 else (lambda n: [random.randint(0, 1) for _ in range(n)])
    L = g(random.randint(1, n)) + [1, 1]; R = g(random.randint(0, n))
    ph = phase(L, R)
    ws = [absw(*c) for c in ph]
    Ns = [len(w) for w, h in ws]
    for i, (w, h) in enumerate(ws):
        M = max(Ns[i:]) - Ns[i]
        gs = wgaps(w)
        f1 = sum(max(0, x - 1) for x in gs) / 2
        rows.append((M - f1, M, f1, fmt(w, h)))
rows.sort(key=lambda r: -r[0])
for r in rows[:25]: print(r)
