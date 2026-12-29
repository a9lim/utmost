"""Which arrivals at the ether-class wall W show the depth-5 suffixes
00001 / 00011 (the halt lane's (8, 3) detector)?  Row: ether, glider(s),
ether, wall (odd cut 13), as ../wall/lib.py compose; record the set of
5-cell suffixes ending at the wall over the run, against W alone.
python3 wallhit.py"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'wall'))
from lib import compose, SPEC
from r110 import step

def suffixes(items, T=900, lead=1400):
    row = compose(items, lead=lead)
    n = len(row); x = int(row, 2); m = (1 << (n + 4)) - 1
    seen = set()
    for t in range(T):
        x = step(x, m)
        b = (x & -x).bit_length() - 1          # wall bit
        s = format((x >> b) & 31, '05b')       # 5 cells ending at the wall
        if t > 30:
            seen.add(s)
    return seen

base = suffixes([('g', 'A', 0, 0), ('wall', 13, 1300)])   # A far away: W alone over the window
print('W alone:', sorted(base))
for g in ['A', 'D1', 'D2', 'C1', 'C2', 'C3']:
    hits = set()
    for j in range(SPEC[g][0]):
        for gap in range(0, 28):
            hits |= suffixes([('g', g, j, 0), ('wall', 13, 40 + gap)], T=600)
    print(g, 'new suffixes:', sorted(hits - base), ' detector fires:', bool(hits & {'00001', '00011'}))
# A trains
for k in (2, 3, 4, 7):
    hits = set()
    for gap in range(0, 28, 3):
        items = [('g', 'A', 0, 0)] + [('g', 'A', 0, 0)] * (k - 1) + [('wall', 13, 40 + gap)]
        hits |= suffixes(items, T=600)
    print('A x%d' % k, 'new:', sorted(hits - base), ' fires:', bool(hits & {'00001', '00011'}))
