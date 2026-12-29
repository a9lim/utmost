"""Catalog compound products (compact same-speed trains and other
auto-registered objects) as objects in their own right.

Reads the auto types saved in a fullcat pickle, re-registers the chosen
ones under stable names (from their family, width and core), and catalogs
every approaching pair between them and the base set (and among
themselves).

python3 -I compounds.py SRC.pkl OUT.pkl NAME1,NAME2,...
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
import lib2        # noqa: E402,F401
import hreg        # noqa: E402,F401
import catalog     # noqa: E402
from st import LIB  # noqa: E402
import fullcat     # noqa: E402
import families    # noqa: E402

PER = {f: (p, d) for f, p, d in st.PERIODS}


def reg(name, fam, w, core):
    p, d = PER[fam]
    g = st.GType(name, core, p, d, fam, w)
    LIB[name] = g
    st._auto[(fam, core, w)] = g
    return g


if __name__ == '__main__':
    src, out, names = sys.argv[1], sys.argv[2], sys.argv[3].split(',')
    info = pickle.load(open(src, 'rb'))['lib']
    comp = []
    for n in names:
        fam, w, core, p, d = info[n]
        nm = n.replace('~', '_').replace('#', 'n')
        try:
            reg(nm, fam, w, core)
            comp.append(nm)
            print('registered', nm, LIB[nm], 'core', len(core), flush=True)
        except Exception as e:      # noqa: BLE001
            print('could not register', n, e, flush=True)
    types = fullcat.BASE + comp
    pairs = [(x, y) for x in types for y in types
             if fullcat.vel(x) > fullcat.vel(y) and (x in comp or y in comp)]
    data = {}
    t0 = time.time()
    for x, y in pairs:
        data[(x, y)] = catalog.classes(x, y, gap=families.gap(x, y))
    print(len(pairs), 'pairs %.0fs' % (time.time() - t0), flush=True)
    lib = {n: (g.fam, g.width, g.core, g.p, g.d) for n, g in LIB.items()}
    pickle.dump({'types': types, 'data': data, 'lib': lib}, open(out, 'wb'))
