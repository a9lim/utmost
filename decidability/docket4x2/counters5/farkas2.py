#!/usr/bin/env python3
"""Farkas certificates over the real transitions only (junk-counter starts and random
configurations), with the engine-aware features: which real transitions combine into a class
cycle that no level can make fall.

    farkas2.py PARTIAL [--target I] [--random N]
"""
import argparse, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
import lplevels as LPL, lpneed as LN, realtr as RT, swaplp as SW, t15lp as T, runsides as RS
from diag15 import starts
from farkas import rows_of


def collect(c, live, njunk, nrand, steps=4000):
    real = {}
    rng = random.Random(1)
    for s in starts(rng, njunk):
        q, l, h, r = RT.parse(s)
        for t, cfg in RT.steps(c, q, l, h, r, steps):
            if t in live:
                real.setdefault(t, cfg)
    rng2 = random.Random(5)
    for _ in range(nrand):
        span = rng2.randint(4, 30); cells = [rng2.randint(0, 1) for _ in range(span)]; p = rng2.randrange(span)
        for t, cfg in RT.steps(c, rng2.randrange(4), list(reversed(cells[:p])), cells[p], cells[p + 1:], 20000):
            if t in live:
                real.setdefault(t, cfg)
    return real


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('partial'); ap.add_argument('--target', type=int, default=0)
    ap.add_argument('--random', type=int, default=400); ap.add_argument('--junk', type=int, default=200)
    a = ap.parse_args()
    c = LPL.Cert(open(a.partial).read().strip('\n').split('\n')[-1])
    trans = c.transitions()
    live = set(t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels))
    real = collect(c, live, a.junk, a.random)
    rl = list(real)
    need = [t for t in rl if not LN.sweep_ok(c, t)]
    FL = LPL.Feats(c.kl, 2, c.dl); FR = LPL.Feats(c.kr, 2, c.dr)
    SW.lfeats(FL); SW.rfeats2(FR, T.project(c.kr, c.dr, RS.auto('0=3.2,1=0.1')[1]))
    R, nv, names = rows_of(c, rl, FL, FR)
    tgt = need[a.target]
    ti_t = rl.index(tgt)
    tr = [k for k, r in enumerate(R) if r[0] == ti_t and r[1] == 0 and r[2] == 0][0]
    rows, cols, vals = [], [], []
    for k, (ti, i, j, co) in enumerate(R):
        for v, f in co.items():
            rows.append(v); cols.append(k); vals.append(float(f))
    AT = sp.csr_matrix((vals, (rows, cols)), shape=(nv, len(R)))
    cobj = np.full(len(R), 1e-3); cobj[tr] = -1.0
    bounds = [(0, None)] * len(R); bounds[tr] = (0, 1)
    res = linprog(cobj, A_ub=AT, b_ub=np.zeros(nv), bounds=bounds, method='highs')
    print('%d real, %d needed; target %s %s: value %s' % (len(rl), len(need), T.show(c, tgt), RT.show(*real[tgt]),
                                                        (-res.fun if res.status == 0 else res.message)))
    by = {}
    for k, (ti, i, j, co) in enumerate(R):
        if res.x[k] > 1e-9:
            by.setdefault(ti, []).append((names[0][i], names[1][j], res.x[k]))
    for ti, lst in sorted(by.items(), key=lambda kv: -sum(x[2] for x in kv[1])):
        t = rl[ti]
        print('  %-34s %-40s %s' % (T.show(c, t), RT.show(*real[t]), ' '.join('%s.%s=%.3g' % x for x in lst[:5])))


if __name__ == '__main__':
    main()
