import sys as _s, os as _o; _s.path.insert(0, _o.path.join(_o.path.dirname(_o.path.abspath(__file__)), '..'))
import random, sys
sys.path.insert(0, '.')
from h6sib import visit, from_cells, step
import gm
random.seed(1); bad = 0; cnt = {}
for t in range(4000):
    L = [random.choice([0, 1, 1]) for _ in range(random.randint(0, 22))]
    # simulate macro to the end
    st = from_cells(L); res = None
    for k in range(20000):
        a = step(st)
        if a[0] != 'dv': res = a[0]; break
        st = a[1]
    if res is None: continue
    g = gm.top(from_cells(L))
    g = {'H': 'halt', 'I': 'inf'}[g]
    cnt[res] = cnt.get(res, 0) + 1
    if g != res:
        bad += 1
        if bad < 5: print('MISMATCH', L, res, g)
print(cnt, 'bad', bad)
