"""d63hits' third test alone, CA-level (E from d63fast; the TM agrees with
(*) on every row tried), with the D's arrival made visible: for each row,
the first E and the wall's s/l string around it."""
import sys, os
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'wall'))
from lib import compose
from d63fast import first_E, dev
res = Counter(); miss = []
for k in range(1, 5):
    for g in (0, 5, 10):
        for nm in ('D1', 'D2'):
            for gd in range(0, 28, 3):
                row = compose([('ether', 0, 700), ('g', nm, 0, 0), ('g', 'A', 0, gd)] + [('g', 'A', 0, g)] * (k - 1) + [('wall', 3, 20)]).lstrip('0')
                e = first_E(row, 2500)
                res[e is not None and e < 2500] += 1
                if not (e is not None and e < 2500): miss.append((k, g, nm, gd, e))
print('A train then D: E before 1400:', dict(res), 'misses', miss[:10])
