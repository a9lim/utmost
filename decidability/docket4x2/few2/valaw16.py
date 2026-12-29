import random, sys
sys.path.insert(0,'.')
from sim import parse
from aw16 import step
tm = parse('0LA0LB_1RB0RC_0RD---_1LA1RA')
def real(t, p, maxs=500):
    t = dict(t); q = 0  # A at p reading 1
    first = True
    for s in range(maxs):
        x = t.get(p, 0)
        if q == 0 and x == 1 and not first: return 'A', {k: v for k, v in t.items() if v}, p
        first = False
        tr = tm[q, x]
        if tr is None: return 'halt', None, None
        a, d, q = tr; t[p] = a; p += d
        nzk = [k for k in t if t[k]]
        if q == 1 and t.get(p, 0) == 0 and all(t.get(i, 0) == 0 for i in range(p + 1, max(nzk + [p]) + 1)): return 'closedR', None, None
        if q == 0 and t.get(p, 0) == 0 and all(t.get(i, 0) == 0 for i in range(min(nzk + [p]), p)): return 'closedL', None, None
    return 'run', None, None
random.seed(3); bad = 0
for _ in range(30000):
    n = random.randint(1, 12)
    t = {i: random.randint(0, 1) for i in range(-n, n)}
    t[0] = 1
    k, t2, q = step(t, 0)
    r, t3, q3 = real(t, 0)
    kk = 'A' if k in 'abcdef' else k
    ok = kk == r and (r != 'A' or ({i: v for i, v in t2.items() if v} == t3 and q == q3))
    if not ok:
        bad += 1
        if bad < 6: print(t, k, q, r, q3)
print('bad', bad)
