"""A halt emission into a lit wall: a uniform single-A flux reaching a W
wall, with a D (D1/D2) and a C2 behind it dropped into the flux between two
A's.  Left to right: ether, K later A's, C2, D, n earlier A's, wall.  If the
C2 plugs the later A's (the 7-cycle), the D runs to the wall in the dark.
Controls: no C2 (the D is overtaken), no D (the plug alone).

python3 -I haltpair.py K WALLGAP
"""
import sys, os
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'wall'))
from lib import compose
def step(x): return (x ^ (x << 1)) | (x & ~(x >> 1))
def E_at(x, y):
    if x & 7 != 3: return False
    k = (~y & (y + 1)).bit_length() - 1
    return k >= 2 and (y >> k) & 3 == 0
def first_E(row, T):
    x = int(row, 2)
    for t in range(T):
        y = step(x)
        if E_at(x, y): return t
        x = y
    return None
K = int(sys.argv[1]); WG = int(sys.argv[2])
res = Counter()
for g in (20, 24, 28, 48, 52, 10, 38):       # first five pluggable classes, last two leaking
    for ja in range(3):
        for d in ('D1', 'D2', None):
            for usec in (True, False):
                if d is None and not usec: continue
                for jd in range(0, 10, 3):
                    for jc in range(0, 7, 2):
                        for gcd in (0, 6, 12):
                            items = [('ether', 0, 200)] + [('g', 'A', ja, g)] * K
                            if usec: items.append(('g', 'C2', jc, g // 2))
                            if d: items.append(('g', d, jd, gcd))
                            items += [('g', 'A', ja, g)] * 3 + [('wall', 3, WG)]
                            row = compose(items).lstrip('0')
                            T = int(1.5 * len(row)) + 6 * WG + 1500
                            e = first_E(row, T)
                            res[(g, d, usec, e is not None)] += 1
                            if d is None: break
                        if d is None: break
                    if d is None: break
for g in (20, 24, 28, 48, 52, 10, 38):
    for d in ('D1', 'D2', None):
        for usec in (True, False):
            a, b = res[(g, d, usec, True)], res[(g, d, usec, False)]
            if a + b: print('spacing', g, d, 'C2' if usec else 'no C2', 'fires', a, 'of', a + b)
