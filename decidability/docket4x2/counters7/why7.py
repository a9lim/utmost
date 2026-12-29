#!/usr/bin/env python3
"""Farkas certificate for an exempt (frontier) step of one real run against the F features of
`../counters6/front.py`: the run's transitions whose weak rows sum against making it strict.

    why7.py PARTIAL START [--right w3|reach] [--target i] [--steps N]
"""
import argparse, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
C6 = os.path.join(HERE, '..', 'counters6')
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, C6)
sys.path.insert(0, os.path.join(HERE, '..', 'counters5'))
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
import lplevels as LPL, lpneed as LN, realtr as RT
import f6, t10run as TR, front as FR6, why6, reach


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('partial'); ap.add_argument('start')
    ap.add_argument('--right', default='reach'); ap.add_argument('--target', type=int, default=0)
    ap.add_argument('--steps', type=int, default=6000); ap.add_argument('--feats', default='F')
    a = ap.parse_args()
    lst, ldd = FR6.left_auto(2)
    rst, rdd = reach.right_auto(3) if a.right == 'reach' else f6.right_auto(3)
    c = LPL.Cert(open(a.partial).read().strip('\n').split('\n')[-1])
    trans = c.transitions()
    live = set(t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels))
    FL, FR, _, _ = (FR6.featsF if a.feats == 'F' else FR6.featsLex)(c, lst, ldd, rst, rdd)
    cm = {x: list(range(len(FR.names))) for x in range(c.kl)}
    q, l, h, r = RT.parse(a.start)
    order = []; ex = {}
    for k, (t, cfg) in enumerate(RT.steps(c, q, l, h, r, a.steps)):
        if c.nonhalt[t[2]]:
            break
        if t in live and t not in ex:
            ex[t] = (k, cfg); order.append(t)

    def rfront(t):
        aa, q_, s_, b = c.decode(t[1])
        return t[0] and s_ == 0 and b == 0 and q_ in (1, 3)
    front = [t for t in order if rfront(t)]
    print('%d real live transitions, %d frontier' % (len(order), len(front)))
    if not front:
        return
    R, nv = why6.rows(c, order, FL, FR, cm)
    tgt = front[a.target]; ti_t = order.index(tgt)
    tr = [j for j, rr in enumerate(R) if rr[0] == ti_t and rr[1] == 0 and rr[2] == 0][0]
    rr_, cc_, vv_ = [], [], []
    for j, (ti, i, jj, co) in enumerate(R):
        for v, f in co.items():
            rr_.append(v); cc_.append(j); vv_.append(float(f))
    AT = sp.csr_matrix((vv_, (rr_, cc_)), shape=(nv, len(R)))
    cobj = np.full(len(R), 1e-3); cobj[tr] = -1.0
    bounds = [(0, None)] * len(R); bounds[tr] = (0, 1)
    res = linprog(cobj, A_ub=AT, b_ub=np.zeros(nv), bounds=bounds, method='highs')
    print('farkas y_t =', res.x[tr], '(1 = cannot be strict)')
    by = {}
    for j, (ti, i, jj, co) in enumerate(R):
        if res.x[j] > 1e-9:
            by.setdefault(ti, []).append((FL.names[i], FR.names[jj], res.x[j]))
    for ti in sorted(by, key=lambda ti: ex[order[ti]][0]):
        t = order[ti]; k, cfg = ex[t]
        print('  %5d %-5s %-50s %s' % (k, 'FRONT' if t in front else '', RT.show(*cfg),
                                       ' '.join('%s.%s=%.2g' % x for x in by[ti][:4])))


if __name__ == '__main__':
    main()
