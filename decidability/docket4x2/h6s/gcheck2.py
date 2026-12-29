import sys as _s, os as _o; _s.path.insert(0, _o.path.join(_o.path.dirname(_o.path.abspath(__file__)), '..'))
import random, sys
from h6sib import from_cells, step, to_cells
import gm
random.seed(2); bad = 0; cnt = {}; skipped = 0
for t in range(3000):
    n = random.randint(1, 7)
    runs = [(random.choice([1,1,2,2,3,4,5,6,7,9,13]), random.choice([1,1,1,1,2,3,4])) for _ in range(n)]
    runs[-1] = (runs[-1][0], None)
    st = list(runs); res = None
    for k in range(200000):
        a = step(st)
        if a[0] != 'dv': res = a[0]; break
        st = a[1]
    if res is None: skipped += 1; continue
    g = {'H': 'halt', 'I': 'inf'}[gm.top(runs)]
    cnt[res] = cnt.get(res, 0) + 1
    if g != res:
        bad += 1
        if bad < 5: print('MISMATCH', runs, res, g)
print(cnt, 'bad', bad, 'skipped', skipped)
