import itertools, sys, random
from frec import F, strip
from collections import Counter

def topstep(X):
    """one exempt bounce: next X, or 'halt'/'closed' (TC visit)."""
    r = F(X)
    if r == 'halt': return 'halt'
    s, M = r
    if s == 'B': return strip([1, 1] + M)
    r2 = F([1] + M[2:])
    if r2 == 'halt': return 'halt'
    s2, N = r2
    if s2 == 'D': return 'closed'
    return strip([1, 1, 1, 0] + N[1:])

def split(X):
    k = 0
    while X[3*k:3*k+3] == [1, 1, 0]: k += 1
    return k, X[3*k:]

def orbit(X, cap=200):
    out = []
    for _ in range(cap):
        k, V = split(X)
        out.append((k, ''.join(map(str, V))))
        if V == [1, 1, 1]: out.append('clean'); break
        X = topstep(X)
        if isinstance(X, str): out.append(X); break
    return out

if __name__ == '__main__':
    random.seed(int(sys.argv[1]))
    for _ in range(int(sys.argv[2])):
        n = random.randint(8, 30)
        X = [1, 1, 0] + [1, 1, 1] + [random.randint(0, 1) for _ in range(n)] + [1]
        o = orbit(X)
        if len(o) > 6:
            print(len(o), o)

def check(N):
    from top import nextB
    c = Counter()
    for n in range(N + 1):
        for bits in itertools.product([0, 1], repeat=n):
            X = [1] + list(bits)
            m = nextB([1, 1, 1, 0] + X); t = topstep(X)
            if m[0] == 'halt': ok = t == 'halt'
            elif m[1][:5] == [1, 1, 1, 0, 1]: ok = t == strip(m[1][4:])
            else: ok = t == 'closed' and m[1][:5] == [0, 1, 1, 1, 0]
            c[ok] += 1
    return c
