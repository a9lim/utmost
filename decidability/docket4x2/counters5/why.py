#!/usr/bin/env python3
"""The junk counters' real transitions plus those of given starts: LP levels until stuck, then
the Farkas certificate of the first stuck needed transition, with each transition's real
configuration.

    why.py PARTIAL START [START ...]
"""
import os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
import lplevels as LPL, lpneed as LN, realtr as RT, swaplp as SW, t15lp as T, runsides as RS
from diag15 import starts
from farkas import rows_of
from culprits import runs


def main():
    c = LPL.Cert(open(sys.argv[1]).read().strip('\n').split('\n')[-1])
    trans = c.transitions()
    live = set(t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels))
    need = set(t for t in trans if not LN.sweep_ok(c, t))
    std = set(x for x in os.environ.get('STD', '').split(',') if x)
    FL = LPL.std_feats(c.kl, 2, c.dl, std) if std else LPL.Feats(c.kl, 2, c.dl)
    FR = LPL.std_feats(c.kr, 2, c.dr, std) if std else LPL.Feats(c.kr, 2, c.dr)
    SW.lfeats(FL); SW.rfeats2(FR, T.project(c.kr, c.dr, RS.auto('0=3.2,1=0.1')[1]))
    rng = random.Random(1)
    ts = {}
    src = {}
    for s, r in zip(starts(rng, 200), runs(c, live, [RT.parse(s) for s in starts(random.Random(1), 200)], 4000)):
        for t, v in r.items():
            ts.setdefault(t, v); src.setdefault(t, 'junk')
    for s in sys.argv[2:]:
        for t, v in runs(c, live, [RT.parse(s)], 20000)[0].items():
            if t not in ts:
                ts[t] = v; src[t] = 'NEW'
    cur = list(ts)
    k = 0
    while any(t in need for t in cur):
        lev = LN.build(c, cur, need, FL, FR)
        if lev is None:
            break
        k += 1
        cur = [t for t in cur if LPL.fall(lev, t) != 'S']
    stuck = [t for t in cur if t in need]
    print('%d levels, %d needed stuck' % (k, len(stuck)))
    if not stuck:
        return
    R, nv, names = rows_of(c, cur, FL, FR)
    tgt = stuck[0]
    ti_t = cur.index(tgt)
    tr = [j for j, r in enumerate(R) if r[0] == ti_t and r[1] == 0 and r[2] == 0][0]
    rows, cols, vals = [], [], []
    for j, (ti, i, jj, co) in enumerate(R):
        for v, f in co.items():
            rows.append(v); cols.append(j); vals.append(float(f))
    AT = sp.csr_matrix((vals, (rows, cols)), shape=(nv, len(R)))
    cobj = np.full(len(R), 1e-3); cobj[tr] = -1.0
    bounds = [(0, None)] * len(R); bounds[tr] = (0, 1)
    res = linprog(cobj, A_ub=AT, b_ub=np.zeros(nv), bounds=bounds, method='highs')
    print('target', T.show(c, tgt), RT.show(*ts[tgt]))
    by = {}
    for j, (ti, i, jj, co) in enumerate(R):
        if res.x[j] > 1e-9:
            by.setdefault(ti, []).append((names[0][i], names[1][jj], res.x[j]))
    for ti, lst in sorted(by.items(), key=lambda kv: -sum(x[2] for x in kv[1])):
        t = cur[ti]
        print('  %-4s %-34s %-42s %s' % (src[t], T.show(c, t), RT.show(*ts[t]), ' '.join('%s.%s=%.3g' % x for x in lst[:5])))


if __name__ == '__main__':
    main()
