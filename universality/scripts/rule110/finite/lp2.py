"""Two-body potential for the clean collision system.

Psi = sum_g e(type g) + sum over ordered pairs (g left of h) w(type g, type h)
with e, w >= 0, the wall W a fixed glider at the right end.  A collision of
adjacent X, Y with products P_1 .. P_k (left to right) changes Psi by
    sum e(P) - e(X) - e(Y) + sum_{i<j} w(P_i, P_j) - w(X, Y)
  + sum_{Z left}  [sum_i w(Z, P_i) - w(Z, X) - w(Z, Y)]
  + sum_{Z right} [sum_i w(P_i, Z) - w(X, Z) - w(Y, Z)].
It is <= -1 in every configuration iff, for every type Z,
    (L)  sum_i w(Z, P_i) <= w(Z, X) + w(Z, Y)
    (R)  sum_i w(P_i, Z) <= w(X, Z) + w(Y, Z)
and (S) the own term is <= -1.  Wall events: A + W -> W, D + W -> F + W
(F at the wall's left, so (L) reads w(Z, F) <= w(Z, D)).  W only ever has
gliders on its left, so w(W, .) is unused.  Psi >= 0 drops by 1 per event,
so a feasible (e, w) proves every evolution of the model finite.

Infeasible -> Farkas certificate (dual ray) printed by support.

python3 -I lp2.py strict|dilute CAT.pkl ... [-xX+Y ...]
"""
import os
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np                       # noqa: E402
from scipy.optimize import linprog       # noqa: E402
from scipy.sparse import lil_matrix      # noqa: E402
import model                             # noqa: E402
from lp import FIX                       # noqa: E402


def rules_of(mode, pkls, exclude=()):
    rules, lib = model.load(pkls, FIX)
    out = []
    for r in rules:
        k = model.kind(r, lib)
        if mode == 'strict' and k != 'strict':
            continue
        if mode == 'dilute' and k not in ('strict', 'train'):
            continue
        if (r.x, r.y) in exclude:
            continue
        prods = model.dilute(r, lib) if mode == 'dilute' else list(r.prods)
        out.append(('%s + %s %s -> %s' % (r.x, r.y, r.cls, ' '.join(prods) or '0'), r.x, r.y, prods))
    for d in ('D1', 'D2'):
        out.append(('%s + W -> F W' % d, d, 'W', ['F', 'W']))
    out.append(('A + W -> W', 'A', 'W', ['W']))
    return out


def build(rules):
    types = sorted({t for _, x, y, p in rules for t in [x, y] + p})
    nt = len(types)
    ti = {t: i for i, t in enumerate(types)}
    # variables: e(t) for t != W, w(s, t) for s != W
    var = {}
    for t in types:
        if t != 'W':
            var[('e', t)] = len(var)
    for s in types:
        if s == 'W':
            continue
        for t in types:
            var[('w', s, t)] = len(var)
    rows = []   # (dict var->coef, rhs, label)
    for name, x, y, prods in rules:
        # (S)
        co = Counter()
        for p in prods:
            if p != 'W':
                co[('e', p)] += 1
        for q in (x, y):
            if q != 'W':
                co[('e', q)] -= 1
        for i in range(len(prods)):
            for j in range(i + 1, len(prods)):
                if prods[i] != 'W':
                    co[('w', prods[i], prods[j])] += 1
        co[('w', x, y)] -= 1
        rows.append((co, -1.0, ('S', name)))
        for z in types:
            # (L): z on the left.  W is never on the left of anything.
            if z != 'W':
                co = Counter()
                for p in prods:
                    co[('w', z, p)] += 1
                co[('w', z, x)] -= 1
                co[('w', z, y)] -= 1
                co = Counter({k: v for k, v in co.items() if v != 0})
                if co:
                    rows.append((co, 0.0, ('L', name, z)))
            # (R): z on the right.  Wall events have nothing on their right;
            # every other event has W on its right (z = W included).
            if y == 'W':
                continue
            co = Counter()
            for p in prods:
                co[('w', p, z)] += 1
            co[('w', x, z)] -= 1
            co[('w', y, z)] -= 1
            co = Counter({k: v for k, v in co.items() if v != 0})
            if co:
                rows.append((co, 0.0, ('R', name, z)))
    return types, var, rows


def solve(types, var, rows):
    n = len(var)
    A = lil_matrix((len(rows), n))
    b = np.zeros(len(rows))
    for i, (co, rhs, lab) in enumerate(rows):
        for k, v in co.items():
            A[i, var[k]] = v
        b[i] = rhs
    A = A.tocsr()
    res = linprog(np.ones(n), A_ub=A, b_ub=b, bounds=[(0, None)] * n, method='highs')
    if res.status == 0:
        return 'potential', res.x
    # dual ray: y >= 0, A^T y >= 0 componentwise, b.y < 0  (b.y = -sum over S rows)
    m = len(rows)
    resd = linprog(b, A_ub=-A.T, b_ub=np.zeros(n), bounds=[(0, None)] * m,
                   A_eq=np.ones((1, m)), b_eq=[1.0], method='highs')
    return 'ray', resd.x


if __name__ == '__main__':
    mode = sys.argv[1]
    excl, args = set(), []
    for a in sys.argv[2:]:
        if a.startswith('-x'):
            excl.add(tuple(a[2:].split('+')))
        else:
            args.append(a)
    rules = rules_of(mode, args, excl)
    types, var, rows = build(rules)
    print(mode, len(rules), 'rules', len(types), 'types', len(var), 'vars', len(rows), 'rows', flush=True)
    kind, x = solve(types, var, rows)
    if kind == 'potential':
        print('POTENTIAL EXISTS')
        inv = {i: k for k, i in var.items()}
        nz = [(inv[i], x[i]) for i in range(len(x)) if x[i] > 1e-7]
        for k, v in sorted(nz, key=lambda z: -z[1])[:80]:
            print('   %-28s %.3f' % (k, v))
        print('   (%d nonzero of %d)' % (len(nz), len(x)))
    else:
        print('NO POTENTIAL; certificate rows:')
        for i in np.argsort(-x):
            if x[i] < 1e-9:
                break
            print('   %.4f  %s' % (x[i], rows[i][2]))
