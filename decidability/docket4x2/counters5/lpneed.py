"""`lplevels.build_level` with strictness asked only of the transitions in `need` (weakness of all
live ones), and the frontier level of `rank::frontier_level` that ends a sweep rank."""
import os, sys
from fractions import Fraction
from math import lcm
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
import lplevels as LPL


def sweep_ok(c, t):
    """As `rank::sweep_ok`: the target keeps the direction and the step is off the frontier."""
    right, src, dst, near, far = t
    a, q, s, b = c.decode(src)
    a2, q2, x, b2 = c.decode(dst)
    act = c.T[(q2, x)]
    same = True if act is None else (act[1] == right)
    frontier = s == 0 and (b == 0 if right else a == 0)
    return same and not frontier


def build(c, live, need, FL, FR, verbose=False, slack_report=0):
    n = c.n
    aL = {k: v.T for k, v in FL.matrices().items()}
    aR = FR.matrices()
    dl, dr = len(FL.names), len(FR.names)
    classes = sorted({t[1] for t in live} | {t[2] for t in live})
    cix = {cl: i for i, cl in enumerate(classes)}
    nv_w = len(classes) * dl * dr
    wvar = lambda cl, i, j: (cix[cl] * dl + i) * dr + j
    rows, cols, vals = [], [], []
    nrow = 0
    tlist = list(live)
    sidx = {}
    strict_rows = []
    for ti, t in enumerate(tlist):
        right, src, dst, near, far = t
        if right:
            b2, x = divmod(far, n); a, w = divmod(near, n)
            P = aR[(b2, x)]; Q = aL[(a, w)]
        else:
            a2, x = divmod(far, n); b, w = divmod(near, n)
            P = aL[(a2, x)]; Q = aR[(b, w)]
        for i in range(dl):
            for j in range(dr):
                coefs = {}
                if right:
                    for k in range(dr):
                        if P[k, j]:
                            v = wvar(src, i, k); coefs[v] = coefs.get(v, 0) + P[k, j]
                    for k in range(dl):
                        if Q[i, k]:
                            v = wvar(dst, k, j); coefs[v] = coefs.get(v, 0) - Q[i, k]
                else:
                    for k in range(dl):
                        if P[i, k]:
                            v = wvar(src, k, j); coefs[v] = coefs.get(v, 0) + P[i, k]
                    for k in range(dr):
                        if Q[k, j]:
                            v = wvar(dst, i, k); coefs[v] = coefs.get(v, 0) - Q[k, j]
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
        return None
    s = res.x[nv_w:]
    strict = set(si for si in range(ns) if s[si] > 1e-7)
    if verbose:
        print('  LP: %d of %d needed can be strict (%d vars, %d rows)' % (len(strict), ns, nvar, nrow), flush=True)
    if not strict:
        return None
    lb2 = lb.copy(); ub2 = ub.copy()
    for si in range(ns):
        v = 1.0 if si in strict else 0.0
        lb2[nv_w + si] = v; ub2[nv_w + si] = v
    cobj2 = np.zeros(nvar); cobj2[:nv_w] = 1.0
    res = linprog(cobj2, A_ub=-A, b_ub=np.zeros(nrow), bounds=list(zip(lb2, ub2)), method='highs')
    if res.status != 0:
        return None
    fr = [Fraction(v).limit_denominator(1000) for v in res.x[:nv_w]]
    den = 1
    for f in fr:
        den = lcm(den, f.denominator)
    sol = [int(f * den) for f in fr]
    lev = LPL.make_level(c, FL, FR, aL, aR, classes, cix, dl, dr, sol)
    bad = [t for t in tlist if LPL.fall(lev, t) == 'F']
    if bad:
        if verbose:
            print('  rounded level fails on %d' % len(bad))
        return None
    return lev


def frontier_level(c):
    """`rank::frontier_level`: (1, seen, ext) per side; a class that moves right is worth `ext`
    of its head cell and right half, one that moves left the same on the left."""
    m, n, kl, kr = c.m, c.n, c.kl, c.kr
    d = 3
    m1 = [1, 0, 0, 1, 0, 0, 1, 0, 1]
    m0 = [1, 0, 0, 0, 1, 0, 0, 1, 1]
    tr = lambda a: [a[j * 3 + i] for i in range(3) for j in range(3)]
    ar = [0] * (kr * n * 9); al = [0] * (kl * n * 9)
    for b in range(kr):
        for x in range(n):
            mt = m0 if (x == 0 and b == 0) else m1
            ar[(b * n + x) * 9:(b * n + x) * 9 + 9] = mt
    for a in range(kl):
        for x in range(n):
            mt = tr(m0) if (x == 0 and a == 0) else tr(m1)
            al[(a * n + x) * 9:(a * n + x) * 9 + 9] = mt
    w = [0] * (c.ncls * 9)
    for a in range(kl):
        for q in range(m):
            for s in range(n):
                act = c.T[(q, s)]
                if act is None:
                    continue
                right = act[1]
                for b in range(kr):
                    off = c.cls(a, q, s, b) * 9
                    if right:
                        row = [0, 1, 1] if (s == 0 and b == 0) else [1, 0, 1]
                        w[off:off + 3] = row
                    else:
                        col = [0, 1, 1] if (s == 0 and a == 0) else [1, 0, 1]
                        for i in range(3):
                            w[off + i * 3] = col[i]
    return dict(d=d, l0=[1, 0, 0], r0=[1, 0, 0], al=al, ar=ar, w=w)
