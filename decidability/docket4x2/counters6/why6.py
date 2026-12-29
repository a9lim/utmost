#!/usr/bin/env python3
"""Farkas certificate for a needed transition of one run that the masked LP of `t10run.py`
cannot make strict: the transitions (in run order) whose weak rows sum against it.

    why6.py PARTIAL START [--wl K --wr K] [--rwhich ...] [--target i]
"""
import argparse, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'counters5'))
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
import lplevels as LPL, lpneed as LN, realtr as RT, t15lp as T
import f6, t10run as TR


def rows(c, live, FL, FR, colmask):
    n = c.n
    aL = {k: v.T for k, v in FL.matrices().items()}; aR = FR.matrices()
    dl, dr = len(FL.names), len(FR.names)
    classes = sorted({t[1] for t in live} | {t[2] for t in live})
    vid = {}
    for cl in classes:
        a = cl // c.kr // c.n // c.m
        for i in range(dl):
            for j in colmask[a]:
                vid[(cl, i, j)] = len(vid)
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
                def add(key, f):
                    v = vid.get(key)
                    if v is not None:
                        co[v] = co.get(v, 0) + f
                if right:
                    for k in range(dr):
                        if P[k, j]: add((src, i, k), P[k, j])
                    for k in range(dl):
                        if Q[i, k]: add((dst, k, j), -Q[i, k])
                else:
                    for k in range(dl):
                        if P[i, k]: add((src, k, j), P[i, k])
                    for k in range(dr):
                        if Q[k, j]: add((dst, i, k), -Q[k, j])
                co = {v: f for v, f in co.items() if f}
                if co or (i == 0 and j == 0):
                    R.append((ti, i, j, co))
    return R, len(vid)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('partial'); ap.add_argument('start')
    ap.add_argument('--wl', type=int, default=3); ap.add_argument('--wr', type=int, default=3)
    ap.add_argument('--rwhich', default='V,S,N,CV,PZt'); ap.add_argument('--target', type=int, default=0)
    ap.add_argument('--steps', type=int, default=6000)
    a = ap.parse_args()
    lst, ldd = f6.left_auto(a.wl); rst, rdd = f6.right_auto(a.wr)
    c = LPL.Cert(open(a.partial).read().strip('\n').split('\n')[-1])
    trans = c.transitions()
    live = set(t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels))
    need = set(t for t in trans if not LN.sweep_ok(c, t))
    FL, FR, pl, pr = TR.feats(c, lst, ldd, rst, rdd, a.rwhich.split(','))
    cm = TR.masks(c, FL, FR, pl, lst)
    q, l, h, r = RT.parse(a.start)
    order = []; ex = {}
    for k, (t, cfg) in enumerate(RT.steps(c, q, l, h, r, a.steps)):
        if c.nonhalt[t[2]]:
            break
        if t in live and t not in ex:
            ex[t] = (k, cfg); order.append(t)
    cur = list(order)
    while any(t in need for t in cur):
        lev, stuck = TR.build(c, cur, need, FL, FR, cm)
        if lev is None:
            break
        cur = [t for t in cur if LPL.fall(lev, t) != 'S']
    stuck = [t for t in cur if t in need]
    print('%d real, %d stuck' % (len(order), len(stuck)))
    if not stuck:
        return
    R, nv = rows(c, cur, FL, FR, cm)
    tgt = stuck[a.target]; ti_t = cur.index(tgt)
    tr = [j for j, rr in enumerate(R) if rr[0] == ti_t and rr[1] == 0 and rr[2] == 0][0]
    rr_, cc_, vv_ = [], [], []
    for j, (ti, i, jj, co) in enumerate(R):
        for v, f in co.items():
            rr_.append(v); cc_.append(j); vv_.append(float(f))
    AT = sp.csr_matrix((vv_, (rr_, cc_)), shape=(nv, len(R)))
    cobj = np.full(len(R), 1e-3); cobj[tr] = -1.0
    bounds = [(0, None)] * len(R); bounds[tr] = (0, 1)
    res = linprog(cobj, A_ub=AT, b_ub=np.zeros(nv), bounds=bounds, method='highs')
    print('farkas y_t =', res.x[tr])
    by = {}
    for j, (ti, i, jj, co) in enumerate(R):
        if res.x[j] > 1e-9:
            by.setdefault(ti, []).append((FL.names[i], FR.names[jj], res.x[j]))
    for ti in sorted(by, key=lambda ti: ex[cur[ti]][0]):
        t = cur[ti]; k, cfg = ex[t]
        print('  %5d %-4s %-44s %s' % (k, 'NEED' if t in need else '', RT.show(*cfg),
                                       ' '.join('%s.%s=%.2g' % x for x in by[ti][:5])))


if __name__ == '__main__':
    main()
