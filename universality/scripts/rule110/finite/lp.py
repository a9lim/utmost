"""Is there a linear energy on glider types that every collision lowers?

Energy Phi = sum of e(type) over gliders present, e >= 0.  Wanted: every
non-crossing rule lowers Phi by at least 1, D + W -> F + W too (e(F) <=
e(D) - 1); crossings keep Phi (same types) and lower the inversion count;
A + W -> W lowers the inversion count.  If such e exists, every evolution
of the model has finitely many collisions (Phi >= 0 drops by 1 per
non-crossing event; between them the inversion count drops).

If not, Farkas: there are y >= 0 on rules (and the wall rule) with
    sum_r y_r (products_r - inputs_r) >= 0 for every type, sum y_r >= 1,
a nonnegative combination of reactions that consumes no species on net:
a type-level engine.  We print the support of a sparse one (minimize the
number of... L1 of y subject to the engine condition, then list).

python3 -I lp.py strict|dilute CAT.pkl ...
"""
import os
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np                     # noqa: E402
from scipy.optimize import linprog     # noqa: E402
import model                           # noqa: E402

FIX = {'G~w4#74': 'G2', 'G~w0#82': 'G5', 'E~w13#80': 'E9'}


def build(mode, pkls, exclude=()):
    rules, lib = model.load(pkls, FIX)
    rows = []
    for r in rules:
        k = model.kind(r, lib)
        if mode == 'strict' and k != 'strict':
            continue
        if mode == 'dilute' and k not in ('strict', 'train'):
            continue
        prods = model.dilute(r, lib) if mode == 'dilute' else r.prods
        if model.crossing(r, prods):
            continue
        if (r.x, r.y) in exclude:
            continue
        net = Counter(prods)
        net.subtract(Counter([r.x, r.y]))
        rows.append(('%s + %s %s -> %s' % (r.x, r.y, r.cls, ' '.join(prods) or '0'), net))
    for d in ('D1', 'D2'):
        net = Counter({'F': 1})
        net.subtract(Counter([d]))
        rows.append(('%s + W -> F + W' % d, net))
    types = sorted({t for _, net in rows for t in net})
    return rows, types


def solve(rows, types):
    idx = {t: i for i, t in enumerate(types)}
    A = np.zeros((len(rows), len(types)))
    for i, (_, net) in enumerate(rows):
        for t, c in net.items():
            A[i, idx[t]] = c
    # primal: A e <= -1, e >= 0
    res = linprog(np.ones(len(types)), A_ub=A, b_ub=-np.ones(len(rows)),
                  bounds=[(0, None)] * len(types), method='highs')
    if res.status == 0:
        return 'energy', dict(zip(types, res.x))
    # Farkas: y >= 0, A^T y >= 0, sum y = 1; sparse-ish: min sum y_i * w_i
    # with w = 1 (L1 fixed) -> use min number via repeated LPs: minimize
    # sum y subject to sum y >= 1 picks a vertex, which is sparse.
    res2 = linprog(np.ones(len(rows)), A_ub=-A.T, b_ub=np.zeros(len(types)),
                   A_eq=np.ones((1, len(rows))), b_eq=[1.0],
                   bounds=[(0, None)] * len(rows), method='highs')
    y = res2.x
    supp = [(rows[i][0], y[i]) for i in range(len(rows)) if y[i] > 1e-9]
    net = Counter()
    for i in range(len(rows)):
        if y[i] > 1e-9:
            for t, c in rows[i][1].items():
                net[t] += y[i] * c
    return 'engine', (supp, {t: round(v, 4) for t, v in net.items() if abs(v) > 1e-9})


if __name__ == '__main__':
    mode = sys.argv[1]
    excl = set()
    args = []
    for a in sys.argv[2:]:
        if a.startswith('-x'):
            x, y = a[2:].split('+')
            excl.add((x, y))
        else:
            args.append(a)
    rows, types = build(mode, args, excl)
    print(mode, len(rows), 'rules,', len(types), 'types')
    kind, out = solve(rows, types)
    if kind == 'energy':
        print('ENERGY EXISTS:')
        for t, v in sorted(out.items(), key=lambda z: -z[1]):
            print('   e(%s) = %.3f' % (t, v))
    else:
        supp, net = out
        print('NO ENERGY; engine (weights normalised to sum 1):')
        for name, w in supp:
            print('   %.4f  %s' % (w, name))
        print('   net production:', net)
