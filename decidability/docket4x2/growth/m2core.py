# Candidate order for the nest condition: core(w) = cells from the first 1 to the far end.
# For A-type y (u = A(y) in place, x = 00y): d = core(u) - core(y) and L(y).
# Order (core, length) works iff d < 0, or d = 0 and L(y) <= 1.
import sys, itertools, random
from collections import Counter
from m2tab import G
sys.setrecursionlimit(1000000)
def s(w): return ''.join('1' if c else '.' for c in w)
def core(w):
    i = 0
    while i < len(w) and w[i] == 0: i += 1
    return len(w) - i
def check(y, C, ex):
    T, v, L, Lam, X = G(y)
    if T != 'A': return
    u = v[2:]
    d = core(u) - core(y); L2 = len(u) - len(y)
    ok = d < 0 or (d == 0 and L2 <= 1)
    C[(d, L2, ok)] += 1
    ex.setdefault((d, L2, ok), s(y) + '  ->  ' + s(u))
if __name__ == '__main__':
    N = int(sys.argv[1]); K = int(sys.argv[2]); M = int(sys.argv[3])
    C = Counter(); ex = {}
    for n in range(1, N + 1):
        for y in itertools.product((0, 1), repeat=n):
            if y[-1]: check(y, C, ex)
    random.seed(5)
    for _ in range(K):
        n = random.randint(5, M); p = random.choice([0.2, 0.35, 0.5, 0.65, 0.8])
        y = tuple(1 if random.random() < p else 0 for _ in range(n)) + (1,)
        if random.random() < 0.5: y = (0,) * random.randint(1, 40) + y
        check(y, C, ex)
    for k in sorted(C): print(k, C[k], ex[k][:160])
