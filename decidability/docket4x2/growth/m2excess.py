# Strong induction on length: F(x) can only run for ever through non-root calls on words
# at least as long as x.  For every non-root call (position p, tape far end f at the time),
# excess e = (f - p + 1) - |x|.  Census of e >= -1 by kind and position, exhaustive.
import sys, itertools
from collections import Counter
from m2tape import Tape, Esc
sys.setrecursionlimit(100000)
C = Counter(); EX = {}
def F(T, q, kind, n, x):
    f = T.far()
    if kind != 'top':
        e = (f - q + 1) - n
        if e >= -1:
            C[(e, kind, q)] += 1
            EX.setdefault((e, kind, q), ''.join('1' if c else '.' for c in x))
    g, s = T.g, T.s
    if q > f: raise Esc
    if g(q) == 1:
        if g(q+1) == 0:
            s(q-2,1); s(q-1,0); s(q,0); s(q+1,1); return 'A'
        s(q-2,1); s(q-1,0); s(q,0); s(q+1,0); return 'A'
    k = 0
    while g(q+1+k) == 1: k += 1
    if k >= 1:
        if q+1+k > f: raise Esc
        F(T, q+2+k, 'tok', n, x)
        s(q-2,1); s(q-1,0)
        for j in range(k): s(q+j,0)
        return 'A'
    r = F(T, q+2, 'zz', n, x)
    if r == 'D':
        s(q-2,1); s(q-1,0); return 'A'
    F(T, q+2, 'nest', n, x)
    s(q-2,0); s(q-1,0); return 'D'
if __name__ == '__main__':
    N = int(sys.argv[1])
    for n in range(1, N+1):
        for x in itertools.product((0,1), repeat=n):
            if not x[-1]: continue
            T = Tape(x)
            try: F(T, 0, 'top', n, x)
            except Esc: pass
    for k in sorted(C): print(k, C[k], EX[k])
