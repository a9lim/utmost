import itertools, sys
from frec import F, strip
from top import nextB
from collections import Counter

def model(X):
    r = F(X)
    if r == 'halt': return ('halt',)
    s, M = r
    if s == 'B': return ('end', strip([1, 1, 1, 0, 1, 1] + M))
    r2 = F([1] + M)
    if r2 == 'halt': return ('halt',)
    s2, M2 = r2
    if s2 == 'D': return ('end', strip([1, 1, 1, 0, 1] + M2))
    return ('end', strip([0, 1, 1, 1] + M2))

# return-shape facts
def shapes(N):
    c = Counter()
    for n in range(N + 1):
        for L in itertools.product([0, 1], repeat=n):
            r = F(list(L))
            if r == 'halt': continue
            s, M = r
            M = M + [0, 0]
            c[(s, tuple(M[:2]) if s == 'D' else M[0])] += 1
    return c

if __name__ == '__main__':
    N = int(sys.argv[1]); c = Counter()
    for n in range(N + 1):
        for bits in itertools.product([0, 1], repeat=n):
            X = [1] + list(bits)
            m = nextB([1, 1, 1, 0] + X); b = model(X)
            c[(m[0], b[0], m[:2] == b[:2])] += 1
    print(c)
    print(shapes(16))
