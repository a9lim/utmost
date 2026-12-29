"""Slow remnants meeting the next char: every loop object slower than an
Ebar (it is overtaken by the char to its right) against an Ebar arriving
from the right, every class, exact (catalog).  Which outcomes leave no
loop object (only A-family going right and B/G-family going left)?

Also: the order of the A period (3, 2) in the remnant-Ebar class group,
i.e. how many spacings mod 2.8 cells the remnant tells apart at fixed d.

python3 remnant.py
"""
import slib  # noqa: F401  (paths)
import catalog
from st import LIB

LOOP = ['Ebar', 'E1', 'E2', 'E3', 'E4', 'C1', 'C2', 'C3', 'D1', 'D2', 'F']
SLOW = ['C1', 'C2', 'C3', 'D1', 'D2', 'F']


def order_32(X):
    G = LIB[X]
    P1, P2 = (G.p, G.d), (30, -8)
    det = P1[0] * P2[1] - P1[1] * P2[0]
    for k in range(1, 200):
        v = (3 * k, 2 * k)
        a = v[0] * P2[1] - v[1] * P2[0]
        b = P1[0] * v[1] - P1[1] * v[0]
        if a % det == 0 and b % det == 0:
            return k, abs(det) // 14


if __name__ == '__main__':
    for X in SLOW:
        k, ncl = order_32(X)
        seen = catalog.classes(X, 'Ebar')
        print('%s + Ebar: %d classes; (3,2) has order %d' % (X, len(seen), k))
        for c, (v1, v2, out, ok) in sorted(seen.items()):
            names = [n for n, v in out]
            fams = [LIB[n].fam if n in LIB else '?' for n in names]
            loop = [n for n in names if n in LOOP]
            tag = ''
            if not ok:
                tag = '  [unsettled]'
            elif not loop and all(f in ('A', 'B', 'Bbar', 'G') for f in fams):
                tag = '  <- no remnant'
            print('  class %-9s %-36s%s' % (c, ' '.join(names) or '(nothing)', tag))
