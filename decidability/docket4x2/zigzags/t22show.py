import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import sim_cycle, T22
from lp2 import split
from absw import absw
from mfut import fmt
random.seed(int(sys.argv[1])); n = int(sys.argv[2])
L = [random.randint(0, 1) for _ in range(n)] + [1, 1]
R = [random.randint(0, 1) for _ in range(n)]
for c in range(int(sys.argv[3])):
    G, nb = split(L)
    if G is None: print('Q'); break
    w, h = absw(L, R)
    print('%3d nb=%d N=%3d %s' % (c, nb, len(w), fmt(w, h)))
    m = sim_cycle(T22, L, R, fuel=100000)
    if m is None or m[0] != 'A': print(m); break
    if m[1] != 0: print('A on 1'); break
    L, R = m[2], m[3]
