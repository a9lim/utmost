"""Register E^n and G^n for larger n (E^(n-1) + B -> E^n, G^(n-1) + B ->
G^n, as the wall and swap lanes made them) and catalog every approaching
pair between the families and the base set.

python3 -I families.py OUT.pkl NE NG
"""
import os
import sys
import time
import pickle
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
sys.path.insert(0, os.path.join(HERE, '..', 'literature'))
import st          # noqa: E402
import lib2        # noqa: E402
import hreg        # noqa: E402,F401
import catalog     # noqa: E402
from st import LIB  # noqa: E402
import fullcat     # noqa: E402


def gap(x, y):
    return 60 + 2 * max(len(c) for c, al, a in LIB[x].phase) + 2 * max(len(c) for c, al, a in LIB[y].phase)


def grow(prefix, start, nmax):
    prev = start
    names = [start]
    for n in range(int(start[1:]) + 1, nmax + 1):
        name = '%s%d' % (prefix, n)
        if name not in LIB:
            seen = catalog.classes(prev, 'B', gap=gap(prev, 'B'))
            outs = set(tuple(nm for nm, v in out) for c, (v1, v2, out, ok) in seen.items())
            assert len(outs) == 1 and len(next(iter(outs))) == 1, (prev, outs)
            lib2._rename(next(iter(outs))[0], name)
        names.append(name)
        prev = name
    return names


if __name__ == '__main__':
    out, NE, NG = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    lib2.build_En(8)
    Es = grow('E', 'E8', NE)
    Gs = grow('G', 'G1', NG)
    for n in Es + Gs:
        g = LIB[n]
        print(n, g, 'core', len(g.core))
    fam = set(['E%d' % n for n in range(6, NE + 1)] + ['G%d' % n for n in range(2, NG + 1)])
    types = fullcat.BASE + sorted(fam - set(fullcat.BASE))
    data = {}
    t0 = time.time()
    pairs = [(x, y) for x in types for y in types
             if fullcat.vel(x) > fullcat.vel(y) and (x in fam or y in fam)]
    for i, (x, y) in enumerate(pairs):
        data[(x, y)] = catalog.classes(x, y, gap=gap(x, y))
    print(len(pairs), 'pairs %.0fs' % (time.time() - t0))
    info = {n: (g.fam, g.width, g.core, g.p, g.d) for n, g in LIB.items()}
    pickle.dump({'types': types, 'data': data, 'lib': info}, open(out, 'wb'))
