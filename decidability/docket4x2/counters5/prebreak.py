#!/usr/bin/env python3
"""Real class transitions of T15 junk counters before their first break crossing (`B` on a 1
with a 1 left of it), and the LP over swap features (or `t15lp.py`'s) on those alone.

    prebreak.py PARTIAL [--feats swap|parse --wl W --wr W] [--n N] [--steps K] [--std TAGS]
"""
import argparse, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
import lplevels as LPL, lpneed as LN, realtr as RT, swaplp as SW, t15lp as T
from diag15 import starts


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('partial')
    ap.add_argument('--feats', default='swap')
    ap.add_argument('--wl', type=int, default=4)
    ap.add_argument('--wr', type=int, default=2)
    ap.add_argument('--n', type=int, default=200)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--steps', type=int, default=4000)
    ap.add_argument('--std', default='')
    ap.add_argument('--levels', type=int, default=-1, help='keep only the first K given levels')
    ap.add_argument('--through', action='store_true', help='follow runs through their breaks')
    ap.add_argument('--ldepth', type=int, default=0)
    ap.add_argument('--random', type=int, default=0, help='also real transitions from N random configurations')
    ap.add_argument('--rdepth', type=int, default=0)
    ap.add_argument('--start', action='append', default=[], help='given starts instead of random ones')
    a = ap.parse_args()
    c = LPL.Cert(open(a.partial).read().strip('\n').split('\n')[-1])
    if a.levels >= 0:
        c.levels = c.levels[:a.levels]
    trans = c.transitions(); tset = set(trans)
    live = set(t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels))
    need = set(t for t in trans if not LN.sweep_ok(c, t))
    rng = random.Random(a.seed)
    real = {}
    for s in (a.start or starts(rng, a.n)):
        q, l, h, r = RT.parse(s)
        for t, cfg in RT.steps(c, q, l, h, r, a.steps):
            qq, left, head, right = cfg
            if not a.through and qq == 1 and head == 1 and left and left[0] == 1:
                break
            if t in live:
                real.setdefault(t, cfg)
    if a.random:
        rng2 = random.Random(5)
        for _ in range(a.random):
            span = rng2.randint(4, 30); cells = [rng2.randint(0, 1) for _ in range(span)]; p = rng2.randrange(span)
            for t, cfg in RT.steps(c, rng2.randrange(4), list(reversed(cells[:p])), cells[p], cells[p + 1:], 20000):
                if t in live:
                    real.setdefault(t, cfg)
    rl = list(real)
    print('%d live, %d of them real before a break, %d needed' % (len(live), len(rl),
                                                                 sum(1 for t in rl if t in need)))
    std = set(x for x in a.std.split(',') if x)
    FL = LPL.std_feats(c.kl, 2, c.dl, std) if std else LPL.Feats(c.kl, 2, c.dl)
    FR = LPL.std_feats(c.kr, 2, c.dr, std) if std else LPL.Feats(c.kr, 2, c.dr)
    if a.feats == 'swap':
        SW.lfeats(FL); SW.rfeats(FR)
    elif a.feats == 'swap2':
        import runsides as RS
        SW.lfeats(FL, ldepth=a.ldepth)
        rho = T.project(c.kr, c.dr, RS.auto('0=3.2,1=0.1')[1])
        SW.rfeats2(FR, rho, delay=a.rdepth)
    else:
        Ls, dl, commit = T.left_auto(a.wl); Rs, dr, erule = T.right_auto(a.wr)
        T.left_feats(FL, T.project(c.kl, c.dl, dl), commit)
        T.right_feats(FR, T.project(c.kr, c.dr, dr), erule)
    cur = list(rl); k = 0
    while any(t in need for t in cur):
        lev = LN.build(c, cur, need, FL, FR, verbose=True)
        if lev is None:
            break
        k += 1
        cur = [t for t in cur if LPL.fall(lev, t) != 'S']
        print('  level %d: %d needed left' % (k, sum(1 for t in cur if t in need)))
    for t in cur:
        if t in need:
            print('  left', T.show(c, t), RT.show(*real[t]))


if __name__ == '__main__':
    main()


def slack(c, live, target, FL, FR, real_ex, top=40):
    """Minimise the total slack over live transitions with every `target` transition strict."""
    import numpy as np, scipy.sparse as sp
    from scipy.optimize import linprog
    n = c.n
    aL = {k: v.T for k, v in FL.matrices().items()}; aR = FR.matrices()
    dl, dr = len(FL.names), len(FR.names)
    classes = sorted({t[1] for t in live} | {t[2] for t in live}); cix = {cl: i for i, cl in enumerate(classes)}
    nv = len(classes) * dl * dr
    wv = lambda cl, i, j: (cix[cl] * dl + i) * dr + j
    rows, cols, vals, rhs = [], [], [], []
    nr = 0
    tl = list(live)
    for ti, t in enumerate(tl):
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
                st = (i == 0 and j == 0 and t in target)
                if not co and not st:
                    continue
                for v, f in co.items():
                    rows.append(nr); cols.append(v); vals.append(float(f))
                rows.append(nr); cols.append(nv + ti); vals.append(1.0)
                rhs.append(1.0 if st else 0.0)
                nr += 1
    nvar = nv + len(tl)
    A = sp.csr_matrix((vals, (rows, cols)), shape=(nr, nvar))
    cobj = np.zeros(nvar); cobj[nv:] = 1.0
    res = linprog(cobj, A_ub=-A, b_ub=-np.array(rhs), bounds=[(0, 100)] * nv + [(0, None)] * len(tl), method='highs')
    print('slack LP status', res.status, 'total slack %.3f' % res.fun)
    sl = res.x[nv:]
    order = sorted(range(len(tl)), key=lambda i: -sl[i])
    for i in order[:top]:
        if sl[i] < 1e-7:
            break
        t = tl[i]
        print('  slack %.3f %s %s' % (sl[i], T.show(c, t), real_ex.get(t, '')))
