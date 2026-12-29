# The nest condition for well-founded induction: for A-type y, A(y) must be below 00y.
# Census of L(y) = |A(y)| - |y| over A-type y (exhaustive to N, plus random words), and for
# L(y) = 2 the comparison of A(y) with 00y (same length) in several orders.
import sys, itertools, random
from collections import Counter
from m2tab import G, strip
sys.setrecursionlimit(1000000)
def s(w): return ''.join('1' if c else '.' for c in w)
def cmp_near(a, b, big):   # lex near-first; big = the symbol that counts as larger
    for p, q in zip(a, b):
        if p != q: return 1 if p == big else -1
    return 0
def cmp_far(a, b, big):
    return cmp_near(a[::-1], b[::-1], big)
def check(y, Lc, ex, cmps):
    T, v, L, Lam, X = G(y)
    if T != 'A': return
    u = v[2:]
    L2 = len(u) - len(y)
    Lc[L2] += 1
    ex.setdefault(L2, s(y))
    if L2 == 2:
        x = (0, 0) + y
        for name, fn in (('near0', lambda a, b: cmp_near(a, b, 0)), ('near1', lambda a, b: cmp_near(a, b, 1)),
                         ('far0', lambda a, b: cmp_far(a, b, 0)), ('far1', lambda a, b: cmp_far(a, b, 1))):
            cmps[(name, fn(u, x))] += 1
if __name__ == '__main__':
    N = int(sys.argv[1]); K = int(sys.argv[2]); M = int(sys.argv[3])
    Lc = Counter(); ex = {}; cmps = Counter()
    for n in range(1, N + 1):
        for y in itertools.product((0, 1), repeat=n):
            if y[-1]: check(y, Lc, ex, cmps)
    print('exhaustive', N, sorted(Lc.items()), {k: ex[k] for k in sorted(ex)})
    print(sorted(cmps.items()))
    random.seed(5); Lc2 = Counter(); ex2 = {}
    for _ in range(K):
        n = random.randint(5, M); p = random.choice([0.2, 0.35, 0.5, 0.65, 0.8])
        y = tuple(1 if random.random() < p else 0 for _ in range(n)) + (1,)
        if random.random() < 0.5: y = (0,) * random.randint(1, 40) + y
        check(y, Lc2, ex2, cmps)
    print('random', sorted(Lc2.items()), {k: ex2[k] for k in sorted(ex2) if k >= 2})
    print(sorted(cmps.items()))
