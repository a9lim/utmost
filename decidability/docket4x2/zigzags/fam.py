import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from qstat import inQ
def fate(L, R, cap=100000):
    k = 0
    while True:
        if inQ(L): return 'Q', k
        m = cycle23(L, R)
        if m[0] != 'A': return m[0], k
        L, R = m[1], m[2]; k += 1
        if k > cap: return 'long', k
for a in range(0, 25):
    L = [0]*a + [1, 1]
    out = []
    for R in ([0, 1], [0], [0, 1, 1, 0, 1], [0, 0, 1]):
        out.append('%s%d' % fate(L, R))
    print(a, out)
