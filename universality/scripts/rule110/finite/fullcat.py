"""Complete two-body catalog over a set of clean glider types.

For every ordered pair (X left, Y right) whose velocities approach
(v_X > v_Y), every collision class (the swap lane's catalog.classes: X's
phase over its period times offsets 14 apart, deduplicated by class mod the
lattice of both periods), the products left to right with world-line
offsets, and whether they settled.  Unknown products are auto-registered
by st.py (names like 'B~w10#3'); their (family, width, core) is saved so a
later pass can extend the closure.

python3 -I fullcat.py OUT.pkl [TYPES]     (default: the base set below)
"""
import os
import pickle
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
sys.path.insert(0, os.path.join(HERE, '..', 'literature'))
import st                     # noqa: E402
import lib2                   # noqa: E402,F401  (E4..E8)
import hreg                   # noqa: E402,F401  (H, Bhat)
import catalog                # noqa: E402
from st import LIB            # noqa: E402

BASE = ['A', 'D1', 'D2', 'C1', 'C2', 'C3', 'F', 'H', 'E1', 'E2', 'E3', 'E4',
        'E5', 'Ebar', 'G1', 'B', 'Bbar', 'Bhat']


def vel(n):
    g = LIB[n]
    return g.d / g.p


def run(types, out):
    data = {}
    t0 = time.time()
    pairs = [(x, y) for x in types for y in types if vel(x) > vel(y)]
    for i, (x, y) in enumerate(pairs):
        t = time.time()
        seen = catalog.classes(x, y)
        data[(x, y)] = seen
        nbad = sum(1 for c, (v1, v2, o, ok) in seen.items() if not ok)
        print('%3d/%d %-5s + %-5s %3d classes %2d unsettled  %.1fs' % (
            i + 1, len(pairs), x, y, len(seen), nbad, time.time() - t), flush=True)
    types_info = {n: (g.fam, g.width, g.core, g.p, g.d) for n, g in LIB.items()}
    with open(out, 'wb') as f:
        pickle.dump({'types': types, 'data': data, 'lib': types_info}, f)
    print('done %.0fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    out = sys.argv[1]
    types = sys.argv[2].split(',') if len(sys.argv) > 2 else BASE
    run(types, out)
