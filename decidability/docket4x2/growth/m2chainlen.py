# chain length: the most nests on one path of the nest tree (a nest F(u) counts 1 plus
# the most nests on a path inside F(u)); max over words of n cells
import sys, functools
from m2tab import strip, words, s
sys.setrecursionlimit(100000)
@functools.lru_cache(maxsize=None)
def Fc(x):
    """(type, word, chain) where chain = most nests on a path below this call"""
    x = strip(x)
    if not x: return ('E', None, 0)
    if x[0] == 1:
        if len(x) == 1: return ('A', (1,0,0,1), 0)
        if x[1] == 0: return ('A', strip((1,0,0,1)+x[2:]), 0)
        return ('A', strip((1,0,0,0)+x[2:]), 0)
    k = 0
    while 1+k < len(x) and x[1+k] == 1: k += 1
    if k >= 1:
        if 1+k >= len(x): return ('E', None, 0)
        T, v, c = Fc(x[2+k:])
        if T == 'E': return ('E', None, c)
        return ('A', strip((1,0)+(0,)*k+v), c)
    T, v, c = Fc(x[2:])
    if T == 'E': return ('E', None, c)
    if T == 'D': return ('A', strip((1,0)+v), c)
    T2, v2, c2 = Fc(v[2:])
    c = max(c, 1 + c2)
    if T2 == 'E': return ('E', None, c)
    return ('D', strip((0,0)+v2), c)
N = int(sys.argv[1])
for n in range(1, N+1):
    best = (-1, None)
    for x in words(n):
        c = Fc(x)[2]
        if c > best[0]: best = (c, x)
    print(n, best[0], s(best[1]))
