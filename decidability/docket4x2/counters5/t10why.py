#!/usr/bin/env python3
"""T10: LP levels over one start's real transitions, then the Farkas certificate of the first
needed transition left, in run order.

    t10why.py PARTIAL START
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'counters3'))
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
import lplevels as LPL, lpneed as LN, realtr as RT, t15lp as T
import t10lp as TL, t10 as T10
from farkas import rows_of


def main():
    c = LPL.Cert(open(sys.argv[1]).read().strip('\n').split('\n')[-1])
    trans = c.transitions()
    live = set(t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels))
    need = set(t for t in trans if not LN.sweep_ok(c, t))
    FL, FR = TL.feats(c, T10.DL, T10.DR, [x for x in os.environ.get('STD', '').split(',') if x])
    q, l, h, r = RT.parse(sys.argv[2])
    order = []; ex = {}
    for k, (t, cfg) in enumerate(RT.steps(c, q, l, h, r, 6000)):
        if t in live and t not in ex:
            ex[t] = (k, cfg); order.append(t)
    cur = list(order)
    while any(t in need for t in cur):
        lev = LN.build(c, cur, need, FL, FR)
        if lev is None:
            break
        cur = [t for t in cur if LPL.fall(lev, t) != 'S']
    stuck = [t for t in cur if t in need]
    print('%d real, %d stuck' % (len(order), len(stuck)))
    if not stuck:
        return
    R, nv, names = rows_of(c, cur, FL, FR)
    tgt = stuck[0]; ti_t = cur.index(tgt)
    tr = [j for j, rr in enumerate(R) if rr[0] == ti_t and rr[1] == 0 and rr[2] == 0][0]
    rows, cols, vals = [], [], []
    for j, (ti, i, jj, co) in enumerate(R):
        for v, f in co.items():
            rows.append(v); cols.append(j); vals.append(float(f))
    AT = sp.csr_matrix((vals, (rows, cols)), shape=(nv, len(R)))
    cobj = np.full(len(R), 1e-3); cobj[tr] = -1.0
    bounds = [(0, None)] * len(R); bounds[tr] = (0, 1)
    res = linprog(cobj, A_ub=AT, b_ub=np.zeros(nv), bounds=bounds, method='highs')
    by = {}
    for j, (ti, i, jj, co) in enumerate(R):
        if res.x[j] > 1e-9:
            by.setdefault(ti, []).append((names[0][i], names[1][jj], res.x[j]))
    for ti in sorted(by, key=lambda ti: ex[cur[ti]][0]):
        t = cur[ti]; k, cfg = ex[t]
        print('  %5d %-4s %-30s %-44s %s' % (k, 'NEED' if t in need else '', T.show(c, t), RT.show(*cfg),
                                          ' '.join('%s.%s=%.2g' % x for x in by[ti][:4])))


if __name__ == '__main__':
    main()
