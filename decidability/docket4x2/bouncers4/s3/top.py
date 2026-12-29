"""Top level: B on the blank right end, left word W = 1110 :: X (nearest first), X[0] = 1.
nextvisit(W): machine to next B on a blank cell right of everything (the right end)."""
import itertools, sys
from frec import F, T, strip
from collections import Counter

def nextB(W, cap=10**6):
    tape = {-1 - i: x for i, x in enumerate(W)}
    pos, q, hi = 0, 1, 0
    for t in range(cap):
        s = tape.get(pos, 0)
        if t > 0 and q == 1 and s == 0 and pos > max([p for p, v in tape.items() if v] + [-10**9]):
            lo = min([p for p, v in tape.items() if v] + [pos])
            return ('end', strip([tape.get(pos - 1 - i, 0) for i in range(pos - lo)]), t)
        a = T[(q, s)]
        if a is None: return ('halt',)
        tape[pos] = a[0]; pos += a[1]; q = a[2]
    return ('fuel',)

def model(X):
    r = F(X)
    if r == 'halt': return ('halt',)
    s, M = r
    if s == 'B': return ('end', strip([1, 1, 1, 0, 1, 1] + M))
    r2 = F([1] + M)
    if r2 == 'halt': return ('halt',)
    s2, M2 = r2
    if s2 == 'D': return ('end', strip([1, 1, 1, 0, 1] + M2))
    return ('end', strip([1, 1, 1, 1, 1, 1] + M2))

if __name__ == '__main__':
    N = int(sys.argv[1]); c = Counter()
    for n in range(N + 1):
        for bits in itertools.product([0, 1], repeat=n):
            X = [1] + list(bits)
            m = nextB([1, 1, 1, 0] + X); b = model(X)
            k = (m[0], b[0], m[:2] == b[:2])
            c[k] += 1
            if not k[2] and c[k] < 4: print(X, m[:2], b)
    print(c)
