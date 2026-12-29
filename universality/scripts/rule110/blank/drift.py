"""Per-B drift arithmetic for blank sources ahead of Cook's gun.

eta(t, x) = 4t + 15x vanishes on the E period (15, -4); eta / 15 is a
position in cells in the E (tape) frame.  Prints:
  - eta per period of every Cook family, and the gun-frame speeds;
  - X + B outcomes (X left, the gun's B arriving from the right) with the
    displacement of X in cells at a fixed time, for X in Ebar, F, E1..E7,
    G1, C1..C3, D1, D2;
  - E^n + B -> E^(n+1): left and right core-edge shifts per absorbed B;
  - A + F, F + Ebar class tables (does anything cross an F?).

python3 -I drift.py
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
import lib2                      # noqa: E402,F401  (registers E4..E8)
import st                        # noqa: E402
import catalog                   # noqa: E402
from st import LIB               # noqa: E402
from fractions import Fraction as Fr

GUN = (77, -20)


def eta(v):
    return 4 * v[0] + 15 * v[1]


def shift_cells(name, v1, v2):
    """Position change of glider `name` from instance v1 to v2 at a common
    time (cells, positive = right = toward the gun)."""
    t = max(v1[0], v2[0]) + 400
    a1, _ = st.core_at(name, v1, t)
    a2, _ = st.core_at(name, v2, t)
    return a2 - a1


print('eta per period, lab speed, gun-frame speed (cells/step):')
for n, p, d in st.PERIODS + [('gun', 77, -20)]:
    v = Fr(d, p)
    print('  %-5s (%3d,%4d) eta %5d  v %8.4f  gun-frame %+8.4f' % (
        n, p, d, eta((p, d)), float(v), float(v - Fr(-20, 77))))

print('\nX + B (B from the right):')
for X in ['Ebar', 'F', 'E1', 'E2', 'E3', 'E4', 'E5', 'E6', 'E7', 'G1',
          'C1', 'C2', 'C3', 'D1', 'D2']:
    seen = catalog.classes(X, 'B')
    for c, (v1, v2, out, ok) in sorted(seen.items()):
        names = ' '.join(n for n, v in out) or '(nothing)'
        extra = ''
        for n, v in out:
            if n == X:
                extra = '  X moved %+d cells (eta %+d)' % (
                    shift_cells(X, v1, v), eta(catalog.disp(X, v1, v)))
        print('  %-4s class %-9s -> %-34s%s%s' % (X, c, names, extra,
                                                 '' if ok else ' [unsettled]'))

print('\nE^n + B -> E^(n+1): core-edge shifts at a common time')
tot = 0
for n in range(1, 8):
    a, b = 'E%d' % n, 'E%d' % (n + 1)
    (c, (v1, v2, out, ok)), = catalog.classes(a, 'B').items()
    (n2, v), = out
    t = max(v1[0], v[0]) + 400
    A0, A1 = st.core_at(a, v1, t)
    B0, B1 = st.core_at(n2, v, t)
    tot += B1 - A1
    print('  %s -> %s  left %+d  right %+d' % (a, n2, B0 - A0, B1 - A1))
print('  right edge: %d cells over 7 B = %.2f cells per B; the gun recedes'
      ' from E speed by 8/15 = 0.53 cells per period' % (tot, tot / 7))

for g1, g2 in [('A', 'F'), ('F', 'Ebar')]:
    seen = catalog.classes(g1, g2)
    print('\n%s + %s: %d classes' % (g1, g2, len(seen)))
    print('\n'.join(catalog.describe(g1, g2, seen)))
