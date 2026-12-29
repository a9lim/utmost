"""Restored reflectors in the catalogs.

R->L with catalyst: a right-moving input R (velocity > 0) and a partner X,
X among the products (same type), and some left-moving product (velocity
< 0) other than X.  L->R with catalyst: a left-moving input L and partner
X restored, with a right-moving product.  Prints each (pair, class) with
the products, and the speed of the catalyst.

python3 -I reflectors.py CAT.pkl ...
"""
import os
import pickle
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model    # noqa: E402

FAMV = {'A': 2 / 3, 'B': -1 / 2, 'Bbar': -1 / 2, 'C': 0.0, 'D': 1 / 5, 'E': -4 / 15,
        'Ebar': -4 / 15, 'F': -1 / 9, 'G': -1 / 3, 'H': -18 / 92}
lib = {}
data = {}
for pk in sys.argv[1:]:
    d = pickle.load(open(pk, 'rb'))
    lib.update(d['lib'])
    data.update(d['data'])


def v(n):
    if n in lib:
        fam, w, core, p, dd = lib[n]
        return dd / p
    return None


rl, lr = [], []
for (x, y), seen in data.items():
    for c, (v1, v2, o, ok) in sorted(seen.items()):
        if not ok:
            continue
        prods = [n for n, vv in o]
        if any(v(n) is None for n in prods):
            continue
        cnt = Counter(prods)
        for R, X in ((x, y), (y, x)):
            if cnt[X] == 0:
                continue
            rest = list(prods)
            rest.remove(X)
            if v(R) > 0 and any(v(n) < 0 for n in rest):
                rl.append((x, y, c, prods, X))
            if v(R) < 0 and any(v(n) > 0 for n in rest):
                lr.append((x, y, c, prods, X))
print('R->L reflections with a restored catalyst:')
for x, y, c, prods, X in rl:
    print('   %s + %s %s -> %s   (catalyst %s, v %.3f)' % (x, y, c, ' '.join(prods), X, v(X)))
print('L->R reflections with a restored catalyst:')
seen = Counter()
for x, y, c, prods, X in lr:
    seen[(x, y, ' '.join(prods), X)] += 1
for (x, y, p, X), k in sorted(seen.items()):
    print('   %s + %s -> %s   (catalyst %s, v %.3f) x%d' % (x, y, p, X, v(X), k))
