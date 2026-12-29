# where can '000' (then a 1 later) sit at or past f0-2?  Report every call start at which the
# tape from f0+OFF on contains 000 before its last 1, with the call kind, start and tape;
# and every 00-token sub-call ('zz') starting past f0.
import sys, random, itertools
from collections import Counter
from m2tape import Tape, Esc
sys.setrecursionlimit(100000)
hits = Counter()
def F(T, q, kind, f0, OFF):
    f = T.far()
    tail = ''.join('1' if T.g(i) else '.' for i in range(f0 + OFF, f + 1))
    if '...' in tail.rstrip('.'):
        hits[('000', kind, q - f0, tail)] += 1
    if kind == 'zz' and q > f0:
        hits[('zz>f0', kind, q - f0, tail)] += 1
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
        F(T, q+2+k, 'tok', f0, OFF)
        s(q-2,1); s(q-1,0)
        for j in range(k): s(q+j,0)
        return 'A'
    r = F(T, q+2, 'zz', f0, OFF)
    if r == 'D':
        s(q-2,1); s(q-1,0); return 'A'
    F(T, q+2, 'nest', f0, OFF)
    s(q-2,0); s(q-1,0); return 'D'
def runx(x, OFF):
    T = Tape(x); f0 = T.far()
    try: F(T, 0, 'top', f0, OFF)
    except Esc: pass
if __name__ == '__main__':
    mode = sys.argv[1]; OFF = int(sys.argv[2])
    if mode == 'all':
        N = int(sys.argv[3])
        for n in range(1, N+1):
            for x in itertools.product((0,1), repeat=n):
                if x[-1]: runx(x, OFF)
    else:
        random.seed(int(sys.argv[3])); M = int(sys.argv[4]); K = int(sys.argv[5])
        for _ in range(K):
            n = random.randint(5, M); p = random.choice([0.2, 0.35, 0.5, 0.65])
            x = tuple(1 if random.random() < p else 0 for _ in range(n)) + (1,)
            if random.random() < 0.4: x = (0,) * random.randint(1, 40) + x
            runx(x, OFF)
    for k, v in sorted(hits.items()): print(k, v)
