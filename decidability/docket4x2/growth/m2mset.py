# Dershowitz-Manna multiset order on zero-run lengths (runs between/before 1s; the far end
# is a 1).  Suffix edges always decrease it.  Nest edges: is zr(A(y)) < zr(00y)?
import sys, itertools, random
from collections import Counter
from m2tab import G
sys.setrecursionlimit(1000000)
def s(w): return ''.join('1' if c else '.' for c in w)
def zr(w):
    out = []; r = 0
    for c in w:
        if c == 0: r += 1
        else:
            if r: out.append(r)
            r = 0
    return Counter(out)
def dm_less(M, N):   # M < N in the multiset order
    if M == N: return False
    X = M - N; Y = N - M      # M = (N - Y) + X ; need every x in X below some y in Y, Y nonempty
    if not Y: return False
    my = max(Y)
    return all(x < my for x in X)
def check(y, C, ex):
    T, v, L, Lam, X = G(y)
    if T != 'A': return
    u = v[2:]; x = (0, 0) + y
    ok = dm_less(zr(u), zr(x))
    C[(ok, L)] += 1
    if not ok: ex.setdefault(L, (s(y), s(u)))
if __name__ == '__main__':
    N = int(sys.argv[1]); K = int(sys.argv[2]); M = int(sys.argv[3])
    C = Counter(); ex = {}
    for n in range(1, N + 1):
        for y in itertools.product((0, 1), repeat=n):
            if y[-1]: check(y, C, ex)
    print('exhaustive', sorted(C.items())); print(ex)
    random.seed(5)
    for _ in range(K):
        n = random.randint(5, M); p = random.choice([0.2, 0.35, 0.5, 0.65, 0.8])
        y = tuple(1 if random.random() < p else 0 for _ in range(n)) + (1,)
        if random.random() < 0.5: y = (0,) * random.randint(1, 40) + y
        check(y, C, ex)
    print('with random', sorted(C.items())); print(ex)
