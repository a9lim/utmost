# Tabulate, over every word y to N cells, the quantities a ledger has to relate:
# R(y) (1-runs), L(y) (net far-end move), Lam (landings), X (max far-end move),
# type, and for A-type y the in-place output u = A(y) (F(y) = 1 0 u).
import sys, itertools, functools
from collections import Counter, defaultdict
sys.setrecursionlimit(1000000)

def strip(w):
    w = list(w)
    while w and w[-1] == 0:
        w.pop()
    return tuple(w)

def R(w):
    return sum(1 for i, c in enumerate(w) if c == 1 and (i == 0 or w[i - 1] == 0))

@functools.lru_cache(maxsize=None)
def G(x):
    """(type, out word, L, Lam, X); type in A, D, E.  For E, out is None and L, Lam, X
    are over the events before the escape."""
    x = strip(x)
    if not x:
        return ('E', None, 0, 0, 0)
    if x[0] == 1:
        if len(x) == 1:
            return ('A', (1, 0, 0, 1), 1, 1, 1)
        if x[1] == 0:
            return ('A', strip((1, 0, 0, 1) + x[2:]), 0, 0, 0)
        if len(x) == 2:
            return ('A', (1,), -3, 0, 0)
        return ('A', strip((1, 0, 0, 0) + x[2:]), 0, 0, 0)
    k = 0
    while 1 + k < len(x) and x[1 + k] == 1:
        k += 1
    if k >= 1:
        if 1 + k >= len(x):
            return ('E', None, 0, 0, 0)
        T, v, L, Lam, X = G(x[2 + k:])
        if T == 'E':
            return ('E', None, L, Lam, X)
        return ('A', strip((1, 0) + (0,) * k + v), L, Lam, X)
    T, v, L, Lam, X = G(x[2:])
    if T == 'E':
        return ('E', None, L, Lam, X)
    if T == 'D':
        return ('A', strip((1, 0) + v), L, Lam, X)
    u = v[2:]
    T2, v2, L2, Lam2, X2 = G(u)
    Xt = max(X, L + X2)
    if T2 == 'E':
        return ('E', None, L + L2, Lam + Lam2, Xt)
    return ('D', strip((0, 0) + v2), L + L2, Lam + Lam2, Xt)

def words(n):
    for x in itertools.product((0, 1), repeat=n):
        if n == 0 or x[-1] == 1:
            yield x

def s(w):
    return ''.join('1' if c else '.' for c in w) if w is not None else '-'

if __name__ == '__main__':
    N = int(sys.argv[1])
    for n in range(1, N + 1):
        c = Counter(); ex = {}
        for y in words(n):
            T, v, L, Lam, X = G(y)
            if T == 'A':
                u = v[2:]
                Tu, vu, Lu, Lamu, Xu = G(u)
                key = ('d', R(y) - L - R(u), 'Xu-Ru', Xu - R(u))
                c[key] += 1
                ex.setdefault(key, (s(y), s(u)))
        print(n, sorted(c.items()))
        for k in sorted(ex):
            print('   ', k, ex[k])
