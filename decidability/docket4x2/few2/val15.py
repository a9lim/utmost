# validate C-walk macro against the real machine: from random (L, x, R) with C at head
import random, sys
sys.path.insert(0,'.')
from sim import parse
from cw15 import step, trim
tm = parse('---0LB_0LC1LC_1RD0LA_1RC0RD')
def real(L, x, R, maxs=200):
    t = {0: x}
    for i, c in enumerate(L): t[-1-i] = c
    for i, c in enumerate(R): t[1+i] = c
    p, q = 0, 2
    for s in range(maxs):
        v = t.get(p, 0); tr = tm[q, v]
        if tr is None: return 'halt', None
        a, d, q = tr; t[p] = a; p += d
        if q == 2:
            lo = min(t); hi = max(t)
            Lr = trim([t.get(p-1-i, 0) for i in range(p-1-lo+1)]) if p-1 >= lo else []
            Rr = trim([t.get(p+1+i, 0) for i in range(hi-p)]) if hi > p else []
            return 'C', (Lr, t.get(p, 0), Rr)
        # closed: C or D reading 0 with blank right
        if q in (2, 3) and t.get(p, 0) == 0 and all(t.get(i, 0) == 0 for i in range(p+1, max(t)+1)):
            return 'closed', None
    return 'run', None
random.seed(5); bad = 0
for _ in range(20000):
    L = [random.randint(0,1) for _ in range(random.randint(0,8))]
    R = [random.randint(0,1) for _ in range(random.randint(0,8))]
    x = random.randint(0,1)
    k, nx = step(L[:], x, R[:])
    r, c = real(L, x, R)
    if nx is not None: nx = (trim(nx[0]), nx[1], trim(nx[2]))
    ok = (k == 'halt' and r == 'halt') or (k == 'closed' and r == 'closed') or (nx is not None and r == 'C' and c == nx)
    if not ok:
        bad += 1
        if bad < 10: print(L, x, R, k, nx, r, c)
print('bad', bad)
