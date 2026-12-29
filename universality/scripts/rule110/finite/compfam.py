"""Catalog chosen compounds against the E^n, G^n families.

compounds.py catalogs compounds against the base set, families.py the
families against the base set; a model holding both needs the pairs
between them too.  This registers the families as families.py does
(E^(n-1) + B -> E^n, G^(n-1) + B -> G^n), the compounds from a fullcat
pickle's auto types as compounds.py does, and catalogs every approaching
pair with one side a compound and the other a family type (E6..E{NE},
G2..G{NG}).

python3 -I compfam.py SRC.pkl OUT.pkl NE NG NAME1,NAME2,...
(NAMEs as in SRC.pkl, e.g. A~w12#21)
"""
import os
import pickle
import sys
import time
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
import families    # noqa: E402
import compounds   # noqa: E402

if __name__ == '__main__':
    src, out, NE, NG, names = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5].split(',')
    lib2.build_En(8)
    Es = families.grow('E', 'E8', NE)
    Gs = families.grow('G', 'G1', NG)
    fam = ['E%d' % n for n in range(6, NE + 1)] + ['G%d' % n for n in range(2, NG + 1)]
    info = pickle.load(open(src, 'rb'))['lib']
    comp = []
    for n in names:
        fm, w, core, p, d = info[n]
        nm = n.replace('~', '_').replace('#', 'n')
        compounds.reg(nm, fm, w, core)
        comp.append(nm)
        print('registered', nm, LIB[nm], flush=True)
    pairs = [(x, y) for x in comp + fam for y in comp + fam
             if fullcat.vel(x) > fullcat.vel(y) and ((x in comp) != (y in comp))]
    data = {}
    t0 = time.time()
    for x, y in pairs:
        data[(x, y)] = catalog.classes(x, y, gap=families.gap(x, y))
        bad = sum(1 for c, (v1, v2, o, ok) in data[(x, y)].items() if not ok)
        print('%-10s + %-10s %3d classes %d unsettled' % (x, y, len(data[(x, y)]), bad), flush=True)
    print(len(pairs), 'pairs %.0fs' % (time.time() - t0), flush=True)
    lib = {n: (g.fam, g.width, g.core, g.p, g.d) for n, g in LIB.items()}
    pickle.dump({'types': fullcat.BASE + comp + fam, 'data': data, 'lib': lib}, open(out, 'wb'))
