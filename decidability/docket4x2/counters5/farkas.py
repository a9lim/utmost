#!/usr/bin/env python3
"""The obstruction to a strict level on one transition: a Farkas certificate, a nonnegative
combination of the live transitions' rows that balances (a cycle of the class graph with
feature weights) and passes through the target.

    farkas.py PARTIAL TARGET_INDEX [--feats swap|none]
"""
import argparse, os, sys, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
import lplevels as LPL, lpneed as LN, realtr as RT, swaplp as SW, t15lp as T


def rows_of(c, live, FL, FR):
    n = c.n
    aL = {k: v.T for k, v in FL.matrices().items()}; aR = FR.matrices()
    dl, dr = len(FL.names), len(FR.names)
    classes = sorted({t[1] for t in live} | {t[2] for t in live}); cix = {cl: i for i, cl in enumerate(classes)}
    wv = lambda cl, i, j: (cix[cl] * dl + i) * dr + j
    R = []
    for ti, t in enumerate(live):
        right, src, dst, near, far = t
        if right:
            b2, x = divmod(far, n); a, w = divmod(near, n); P = aR[(b2, x)]; Q = aL[(a, w)]
        else:
            a2, x = divmod(far, n); b, w = divmod(near, n); P = aL[(a2, x)]; Q = aR[(b, w)]
        for i in range(dl):
            for j in range(dr):
                co = {}
                if right:
                    for k in range(dr):
                        if P[k, j]: co[wv(src, i, k)] = co.get(wv(src, i, k), 0) + P[k, j]
                    for k in range(dl):
                        if Q[i, k]: co[wv(dst, k, j)] = co.get(wv(dst, k, j), 0) - Q[i, k]
                else:
                    for k in range(dl):
                        if P[i, k]: co[wv(src, k, j)] = co.get(wv(src, k, j), 0) + P[i, k]
                    for k in range(dr):
                        if Q[k, j]: co[wv(dst, i, k)] = co.get(wv(dst, i, k), 0) - Q[k, j]
                co = {v: f for v, f in co.items() if f}
                if co or (i == 0 and j == 0):
                    R.append((ti, i, j, co))
    return R, len(classes) * dl * dr, (FL.names, FR.names)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('partial'); ap.add_argument('target', type=int)
    ap.add_argument('--feats', default='swap')
    a = ap.parse_args()
    c = LPL.Cert(open(a.partial).read().strip('\n').split('\n')[-1])
    trans = c.transitions()
    live = [t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels)]
    need = [t for t in live if not LN.sweep_ok(c, t)]
    tgt = need[a.target]
    FL = LPL.Feats(c.kl, 2, c.dl); FR = LPL.Feats(c.kr, 2, c.dr)
    if a.feats == 'swap':
        SW.lfeats(FL); SW.rfeats(FR)
    R, nv, names = rows_of(c, live, FL, FR)
    ti_t = live.index(tgt)
    tr = [k for k, r in enumerate(R) if r[0] == ti_t and r[1] == 0 and r[2] == 0][0]
    # max y_tr s.t. A^T y <= 0, y >= 0, y_tr <= 1
    rows, cols, vals = [], [], []
    for k, (ti, i, j, co) in enumerate(R):
        for v, f in co.items():
            rows.append(v); cols.append(k); vals.append(float(f))
    AT = sp.csr_matrix((vals, (rows, cols)), shape=(nv, len(R)))
    cobj = np.zeros(len(R)); cobj[tr] = -1.0
    # prefer sparse certificates: small penalty on total weight
    cobj += 1e-4
    bounds = [(0, None)] * len(R); bounds[tr] = (0, 1)
    res = linprog(cobj, A_ub=AT, b_ub=np.zeros(nv), bounds=bounds, method='highs')
    print('target', T.show(c, tgt), 'certificate value', -res.fun if res.status == 0 else res.message)
    y = res.x
    by = {}
    for k, (ti, i, j, co) in enumerate(R):
        if y[k] > 1e-9:
            by.setdefault(ti, []).append((names[0][i], names[1][j], y[k]))
    # example configurations from random runs
    rng = random.Random(5); ex = {}
    for _ in range(300):
        span = rng.randint(4, 30); cells = [rng.randint(0, 1) for _ in range(span)]; p = rng.randrange(span)
        for t, cfg in RT.steps(c, rng.randrange(4), list(reversed(cells[:p])), cells[p], cells[p + 1:], 20000):
            ex.setdefault(t, RT.show(*cfg))
    print('%d transitions in the certificate' % len(by))
    for ti, lst in sorted(by.items(), key=lambda kv: -sum(x[2] for x in kv[1])):
        t = live[ti]
        print('  %-36s %-40s %s' % (T.show(c, t), ex.get(t, '-'), ' '.join('%s.%s=%.3g' % x for x in lst[:6])))


if __name__ == '__main__':
    main()
