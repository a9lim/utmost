"""Additive content measures on a side's real call edges, by LP.

lpw.py SPEC SIDE N [k] [all]
mu(q, w) = c_q + sum over the k-grams g of w (inside its support, the far end padded with one
blank) of wt[g] * count(g, w), lexicographic with the extent: every edge needs
mu(child) <= mu(parent), and mu(child) <= mu(parent) - 1 unless the child's word is shorter.
Edges into a lower stratum are free; every assignment of strata is tried (best first).
Reports, per strata, whether an LP solution exists and, if not, how few edges a solution of
the LP with slack misses.
"""
import sys, os, itertools, collections
import numpy as np
from scipy.optimize import linprog
from cg import Side, S, wstr
from meas import edges

spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
k = int(sys.argv[4]) if len(sys.argv) > 4 else 1
sd = Side(spec, side)
if 'all' in sys.argv[5:] or sd.dfa is None:
    sd.dfa = None
E = edges(sd, N)
grams = [g for g in itertools.product((0, 1), repeat=k)]
gi = {g: i for i, g in enumerate(grams)}
L = sd.lent
nv = len(grams) + len(L)


def feat(q, w):
    f = [0] * nv
    ww = tuple(w) + (0,) * (k - 1)
    for i in range(len(w)):
        f[gi[ww[i:i + k]]] += 1
    f[len(grams) + L.index(q)] += 1
    return f


rows = collections.Counter()
for (q, w, i, q2, u) in E:
    fp = feat(q, w)
    fc = feat(q2, u)
    d = tuple(a - b for a, b in zip(fp, fc))   # mu(p) - mu(c) = wt . d
    need = 0 if len(u) < len(w) else 1
    rows[(q, q2, d, need)] += 1


def solve(st):
    A = []
    b = []
    for (q, q2, d, need), c in rows.items():
        if st[q2] < st[q]:
            continue
        if st[q2] > st[q]:
            return None
        A.append([-x for x in d])
        b.append(-need)
    if not A:
        return np.zeros(nv)
    cb = 0 if os.environ.get("NOC") else 1e4
    bounds = [(0, 1e4)] * len(grams) + [(-cb, cb)] * len(L)
    r = linprog(np.ones(nv), A_ub=np.array(A, dtype=float), b_ub=np.array(b, dtype=float), bounds=bounds, method='highs')
    return r.x if r.status == 0 else None


print(spec, side, 'N', N, 'k', k, 'edges', len(E), 'constraint rows', len(rows))
found = 0
for strata in itertools.product(range(len(L)), repeat=len(L)):
    if min(strata) != 0:
        continue
    st = dict(zip(L, strata))
    x = solve(st)
    if x is not None:
        found += 1
        if found <= 3:
            print('  strata', ''.join('%s%d' % (S[q], s) for q, s in zip(L, strata)),
                  'wt', ' '.join('%s:%.3g' % (''.join(map(str, g)), x[i]) for i, g in enumerate(grams) if abs(x[i]) > 1e-9),
                  'c', ' '.join('%s:%.3g' % (S[q], x[len(grams) + j]) for j, q in enumerate(L)))
print('  feasible strata:', found)
