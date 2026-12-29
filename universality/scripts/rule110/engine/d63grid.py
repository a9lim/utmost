"""R110D63's event E (d63fast) over what reaches a W wall, with 1400 ether
cells on the left so the row's own left front (whose A's overtake and
break a slow D) stays out of the way, and the wall cuts whose first rows
are already W (cuts 6, 10, 12 fire E in their first 2 to 4 steps, a
transient of the cut).  D1/D2 at every phase, gap 0..13, cut; A trains of
1..8 at every phase, spacing 0..13; and a D with 1..4 A's ahead of it."""
import sys, os
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'wall'))
from lib import compose, SPEC
from d63fast import first_E, dev
CUTS = [3, 7, 9, 11, 13]
L = ('ether', 0, 1400)
res = Counter(); lag = Counter()
for nm in ('D1', 'D2'):
    for j in range(SPEC[nm][0]):
        for gap in range(14):
            for cut in CUTS:
                row = compose([L, ('g', nm, j, 0), ('wall', cut, 10 + gap)]).lstrip('0')
                e = first_E(row, 1500); d = dev(row, 1500)
                res[e is not None] += 1
                if e is not None and d: lag[e - d[0]] += 1
print('D at a W wall:', dict(res), '| E minus first 6-suffix deviation:', dict(sorted(lag.items())))
res = Counter(); bad = []
for k in range(1, 9):
    for j in range(SPEC['A'][0]):
        for g in range(14):
            for cut in CUTS:
                row = compose([L] + [('g', 'A', j, g)] * k + [('wall', cut, 20)]).lstrip('0')
                e = first_E(row, 2000)
                res[e is None] += 1
                if e is not None: bad.append((k, j, g, cut, e))
print('A trains, no E in 2000 steps:', dict(res), bad[:6])
res = Counter(); bad = []
for k in range(1, 5):
    for g in (0, 3, 7, 10):
        for nm in ('D1', 'D2'):
            for j in range(SPEC[nm][0]):
                for gd in (0, 5, 11):
                    row = compose([L, ('g', nm, j, 0), ('g', 'A', 0, gd)] + [('g', 'A', 0, g)] * (k - 1) + [('wall', 3, 20)]).lstrip('0')
                    e = first_E(row, 3500); d = dev(row, 3500)
                    # the D's arrival: the last deviation burst
                    ok = e is not None
                    res[ok] += 1
                    if not ok: bad.append((k, g, nm, j, gd))
print('D behind 1..4 A trains:', dict(res), bad[:6])
