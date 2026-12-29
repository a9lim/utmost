# every call F(.) start in the grown/near-far region: kind (sub of tok/00, nest), start - f0,
# far end - f0 at the time, and the tape from f0-4 on.  Exhaustive to N cells; counts patterns.
import sys
from collections import Counter
from m2tape import Tape, Esc
from m2tab import words
sys.setrecursionlimit(100000)
def F(T, q, kind, log, f0):
    f = T.far()
    log.append((kind, q - f0, f - f0, ''.join('1' if T.g(i) else '.' for i in range(f0 - 4, f + 1))))
    g, s = T.g, T.s
    if q > f: raise Esc
    if g(q) == 1:
        if q == f:
            s(q-2,1); s(q-1,0); s(q,0); s(q+1,1); return 'A'
        if g(q+1) == 0:
            s(q-2,1); s(q-1,0); s(q,0); s(q+1,1); return 'A'
        s(q-2,1); s(q-1,0); s(q,0); s(q+1,0); return 'A'
    k = 0
    while g(q+1+k) == 1: k += 1
    if k >= 1:
        if q+1+k > f: raise Esc
        F(T, q+2+k, 'tok', log, f0)
        s(q-2,1); s(q-1,0)
        for j in range(k): s(q+j,0)
        return 'A'
    r = F(T, q+2, 'zz', log, f0)
    if r == 'D':
        s(q-2,1); s(q-1,0); return 'A'
    F(T, q+2, 'nest', log, f0)
    s(q-2,0); s(q-1,0); return 'D'
if __name__ == '__main__':
    N = int(sys.argv[1]); TH = int(sys.argv[2])
    c = Counter()
    for n in range(1, N+1):
        for x in words(n):
            T = Tape(x); log = []
            f0 = T.far()
            try: F(T, 0, 'top', log, f0)
            except Esc: pass
            for kind, dq, df, tp in log:
                if dq >= TH: c[(kind, dq, df, tp)] += 1
    for k in sorted(c, key=lambda k: (k[1], k[0], k[2])): print(k, c[k])
