#!/usr/bin/env python3
"""T10: the sweep over the unit-parse sides of `f6.py`, then LP levels over its zone features.

    t10run.py [--wl K] [--wr K] [--time S] [--partial FILE] [--keep FILE] [--out FILE]
              [--real N]

`--real N`: the LP over the class transitions of N structured real runs only (a quick test of
the features), not the whole class graph.
"""
import argparse, os, subprocess, sys, tempfile, random
from fractions import Fraction
from math import lcm
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'counters5'))
import lplevels as LPL, lpneed as LN
from t15lp import project
import f6

U = os.environ.get('UTMOST', os.path.join(HERE, '..', '..', '..', 'target', 'release', 'utmost'))


def sweep(dl, dr, time, keep):
    with tempfile.TemporaryDirectory() as tmp:
        sides = os.path.join(tmp, 'sides.txt'); part = keep or os.path.join(tmp, 'partial.txt')
        open(sides, 'w').write('%d\t%d\t%s\t%s\n' % (len(dl) // 2, len(dr) // 2,
                                                     ','.join(map(str, dl)), ','.join(map(str, dr))))
        env = dict(os.environ, UTMOST_RANK_SIDES=sides, UTMOST_RANK_PARTIAL=part)
        r = subprocess.run([U, 'rank', f6.SPEC, '--sweep', '--threads', '1', '--time-limit', str(time),
                            '--closed', '@' + f6.CLOSED], env=env, capture_output=True, text=True)
        print('\n'.join(r.stdout.strip().split('\n')[-2:]), flush=True)
        return open(part).read().strip('\n').split('\n')[-1]


def feats(c, lst, ldd, rst, rdd, rwhich):
    FL = LPL.Feats(c.kl, 2, c.dl); FR = LPL.Feats(c.kr, 2, c.dr)
    pl = project(c.kl, c.dl, ldd); pr = project(c.kr, c.dr, rdd)
    f6.lrules(f6.Proj(FL, pl, lst))
    f6.rrules(f6.Proj(FR, pr, rst), rwhich)
    return FL, FR, pl, pr


def masks(c, FL, FR, pl, lst):
    """Allowed (i, j) per class: every left feature, the right features of the two phases the
    cell after the head can have."""
    ridx = {nm: j for j, nm in enumerate(FR.names)}
    out = {}
    for a in range(c.kl):
        ph = lst[pl[a]][0]
        phs = {f6.rphase(ph, 0), f6.rphase(ph, 1)}
        cols = [0] + [j for nm, j in ridx.items() if nm != '1' and nm[-1] in phs and nm[:-1] + nm[-1] == nm and nm[-1] in 'UDC']
        cols = [0] + [j for nm, j in ridx.items() if j and nm[-1] in phs]
        out[a] = sorted(set(cols))
    return out


def build(c, live, need, FL, FR, colmask, verbose=False):
    n = c.n
    aL = {k: v.T for k, v in FL.matrices().items()}
    aR = FR.matrices()
    dl, dr = len(FL.names), len(FR.names)
    classes = sorted({t[1] for t in live} | {t[2] for t in live})
    vid = {}
    for cl in classes:
        a = cl // c.kr // c.n // c.m
        for i in range(dl):
            for j in colmask[a]:
                vid[(cl, i, j)] = len(vid)
    nv_w = len(vid)
    rows, cols, vals = [], [], []
    nrow = 0
    tlist = list(live)
    strict_rows = []
    for ti, t in enumerate(tlist):
        right, src, dst, near, far = t
        if right:
            b2, x = divmod(far, n); a, w = divmod(near, n)
            P = aR[(b2, x)]; Q = aL[(a, w)]
        else:
            a2, x = divmod(far, n); b, w = divmod(near, n)
            P = aL[(a2, x)]; Q = aR[(b, w)]
        # nonzero structure
        for i in range(dl):
            for j in range(dr):
                coefs = {}
                if right:
                    for k in range(dr):
                        if P[k, j]:
                            v = vid.get((src, i, k))
                            if v is not None:
                                coefs[v] = coefs.get(v, 0) + P[k, j]
                    for k in range(dl):
                        if Q[i, k]:
                            v = vid.get((dst, k, j))
                            if v is not None:
                                coefs[v] = coefs.get(v, 0) - Q[i, k]
                else:
                    for k in range(dl):
                        if P[i, k]:
                            v = vid.get((src, k, j))
                            if v is not None:
                                coefs[v] = coefs.get(v, 0) + P[i, k]
                    for k in range(dr):
                        if Q[k, j]:
                            v = vid.get((dst, i, k))
                            if v is not None:
                                coefs[v] = coefs.get(v, 0) - Q[k, j]
                coefs = {v: cf for v, cf in coefs.items() if cf}
                if not coefs and not (i == 0 and j == 0 and t in need):
                    continue
                for v, cf in coefs.items():
                    rows.append(nrow); cols.append(v); vals.append(float(cf))
                if i == 0 and j == 0 and t in need:
                    strict_rows.append((ti, nrow))
                nrow += 1
    ns = len(strict_rows)
    nvar = nv_w + ns
    for si, (ti, r) in enumerate(strict_rows):
        rows.append(r); cols.append(nv_w + si); vals.append(-1.0)
    A = sp.csr_matrix((vals, (rows, cols)), shape=(nrow, nvar))
    cobj = np.zeros(nvar); cobj[nv_w:] = -1.0
    lb = np.zeros(nvar); ub = np.full(nvar, np.inf); ub[nv_w:] = 1.0
    res = linprog(cobj, A_ub=-A, b_ub=np.zeros(nrow), bounds=list(zip(lb, ub)), method='highs')
    if res.status != 0:
        if verbose:
            print('LP status', res.status, res.message)
        return None, []
    s = res.x[nv_w:]
    strict = set(si for si in range(ns) if s[si] > 1e-7)
    if verbose:
        print('  LP: %d of %d needed can be strict (%d vars, %d rows)' % (len(strict), ns, nvar, nrow), flush=True)
    stuck = [tlist[ti] for si, (ti, r) in enumerate(strict_rows) if si not in strict]
    if not strict:
        return None, stuck
    lb2 = lb.copy(); ub2 = ub.copy()
    for si in range(ns):
        v = 1.0 if si in strict else 0.0
        lb2[nv_w + si] = v; ub2[nv_w + si] = v
    cobj2 = np.zeros(nvar); cobj2[:nv_w] = 1.0
    res = linprog(cobj2, A_ub=-A, b_ub=np.zeros(nrow), bounds=list(zip(lb2, ub2)), method='highs')
    if res.status != 0:
        return None, stuck
    fr = [Fraction(v).limit_denominator(int(os.environ.get("T10DEN", "1000"))) for v in res.x[:nv_w]]
    den = 1
    for f in fr:
        den = lcm(den, f.denominator)
    sol = [0] * (len(classes) * dl * dr)
    cix = {cl: i for i, cl in enumerate(classes)}
    for (cl, i, j), v in vid.items():
        sol[(cix[cl] * dl + i) * dr + j] = int(fr[v] * den)
    lev = LPL.make_level(c, FL, FR, aL, aR, classes, cix, dl, dr, sol)
    bad = [t for t in tlist if LPL.fall(lev, t) == 'F']
    if bad:
        if verbose:
            print('  rounded level fails on %d' % len(bad))
        return None, stuck
    return lev, stuck


MODE = os.environ.get('T10START', 'full')


def struct_start(rng):
    n = rng.randint(1, 10)
    pf, ps, pe = rng.choice([0.05, 0.15, 0.3]), rng.choice([0, 0.05, 0.15]), rng.choice([0, 0.02, 0.1])
    if MODE == 'zones':
        ps = pe = 0
    t = [1, 1]
    for _ in range(n):
        r = rng.random()
        a = 1 if r < pf else (2 if r < pf + ps else 0)
        t += [1] * a + [0, rng.randint(0, 1), 1 if rng.random() < pe else 0]
    if rng.random() < 0.5:
        t += [1, 0, 1]
    return (1, [], t[0], t[1:])


def real_transitions(c, live, starts, nsteps):
    import realtr as RT
    out = {}
    for (q, l, h, r) in starts:
        g = RT.steps(c, q, l, h, r, nsteps)
        for t, cfg in g:
            if t in live:
                out.setdefault(t, cfg)
            src = t[1]
            if c.nonhalt[t[2]]:
                break
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--wl', type=int, default=3); ap.add_argument('--wr', type=int, default=3)
    ap.add_argument('--time', default='300'); ap.add_argument('--partial'); ap.add_argument('--keep')
    ap.add_argument('--out'); ap.add_argument('--real', type=int, default=0)
    ap.add_argument('--rwhich', default='V,S,N,CV,PZt'); ap.add_argument('--steps', type=int, default=4000)
    ap.add_argument('--start')
    a = ap.parse_args()
    lst, ldd = f6.left_auto(a.wl); rst, rdd = f6.right_auto(a.wr)
    line = open(a.partial).read().strip('\n').split('\n')[-1] if a.partial else sweep(ldd, rdd, a.time, a.keep)
    c = LPL.Cert(line)
    trans = c.transitions()
    live = [t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels)]
    need = set(t for t in trans if not LN.sweep_ok(c, t))
    print('%d x %d, %d levels, %d live, %d needed' % (c.kl, c.kr, len(c.levels), len(live),
                                                     sum(1 for t in live if t in need)), flush=True)
    FL, FR, pl, pr = feats(c, lst, ldd, rst, rdd, a.rwhich.split(','))
    cm = masks(c, FL, FR, pl, lst)
    print('features: left %d, right %d' % (len(FL.names), len(FR.names)), flush=True)
    import realtr as RT
    if a.real or a.start:
        rng = random.Random(1)
        starts = [struct_start(rng) for _ in range(a.real)]
        if a.start:
            starts.append(RT.parse(a.start))
        rt = real_transitions(c, set(live), starts, a.steps)
        cur = list(rt)
        print('%d real live transitions, %d needed' % (len(cur), sum(1 for t in cur if t in need)))
    else:
        cur = list(live)
    k = 0
    while any(t in need for t in cur):
        lev, stuck = build(c, cur, need, FL, FR, cm, verbose=True)
        if lev is None:
            print('stuck: %d needed' % len(stuck))
            if a.real or a.start:
                for t in stuck[:15]:
                    print('   ', RT.show(*rt[t]))
            break
        k += 1
        lev = LPL.compress(c, lev)
        cur = [t for t in cur if LPL.fall(lev, t) != 'S']
        c.levels.append(lev)
        print('  level %d: d=%d max %d, %d needed left' % (len(c.levels), lev['d'], max(lev['w']),
                                                         sum(1 for t in cur if t in need)), flush=True)
    left = [t for t in cur if t in need]
    if left:
        print('no rank: %d needed left' % len(left))
        sys.exit(1)
    if not (a.real or a.start):
        c.levels.append(LN.frontier_level(c))
        assert LPL.check(c, trans)
        if a.out:
            open(a.out, 'a').write(c.line() + '\n')
    print('RANK: %d levels' % len(c.levels))


if __name__ == '__main__':
    main()
