#!/usr/bin/env python3
"""spanint.py SPEC FEATS...: an integral potential by MILP (weights >= 1, g >= 0, least total
weight), printed, then checked on random configurations by simulation."""
import sys, random
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
import spanlp2

def solve_int(spec, feats):
    T, stL, dL, stR, dR, var, rows, labels = spanlp2.build(spec, feats, feats)
    nv = len(var); nr = len(rows)
    A = lil_matrix((nr, nv))
    for i, r in enumerate(rows):
        for j, c in r.items():
            if c: A[i, j] += c
    lb = np.zeros(nv); ub = np.full(nv, np.inf)
    for key, j in var.items():
        if key[0] in ('wL', 'wR'):
            if key[1] == 0 and key[2] == 0: ub[j] = 0
            else: lb[j] = 1
    c = np.zeros(nv)
    for key, j in var.items():
        c[j] = 1 if key[0] in ('wL', 'wR') else 0.001
    res = milp(c, constraints=LinearConstraint(A.tocsr(), -np.inf, 0), integrality=np.ones(nv),
               bounds=Bounds(lb, ub))
    if res.status != 0: return None
    x = np.round(res.x).astype(int)
    sol = {key: int(x[j]) for key, j in var.items()}
    return T, stL, dL, stR, dR, sol

def classes(d, half):
    # half nearest first; class from far end
    a = 0
    for x in reversed(half): a = d(a, x)
    return a

def value(sol, dL, dR, q, left, s, right):
    def phi(side, d, half):
        tot = 0; a = 0
        for x in reversed(half):
            tot += sol.get((side, a, x), 0); a = d(a, x)
        return tot, a
    pl, a = phi('wL', dL, left); pr, b = phi('wR', dR, right)
    return pl + pr + sol.get(('g', a, q, s, b), 0)

def trimlen(h):
    h = list(h)
    while h and h[-1] == 0: h.pop()
    return len(h)

def simcheck(T, dL, dR, sol, trials=3000, seed=1):
    rnd = random.Random(seed); worst = 0
    for _ in range(trials):
        L = rnd.randint(0, 14); R = rnd.randint(0, 14)
        left = [rnd.randint(0, 1) for _ in range(L)] + [0] * rnd.randint(0, 3)
        right = [rnd.randint(0, 1) for _ in range(R)] + [0] * rnd.randint(0, 3)
        q = rnd.randrange(4); s = rnd.randint(0, 1)
        v0 = value(sol, dL, dR, q, left, s, right)
        for t in range(20000):
            v = value(sol, dL, dR, q, left, s, right)
            assert v >= trimlen(left) + trimlen(right), 'bound'
            act = T[q, s]
            if act is None: break
            w, d, q2 = act
            if d == 1:
                left = [w] + left; s = right[0] if right else 0; right = right[1:]
            else:
                right = [w] + right; s = left[0] if left else 0; left = left[1:]
            q = q2
            v2 = value(sol, dL, dR, q, left, s, right)
            assert v2 <= v, ('rise', t, v, v2)
    return True

if __name__ == '__main__':
    spec = sys.argv[1]; feats = sys.argv[2:]
    out = solve_int(spec, feats)
    if out is None: print('no integral solution'); sys.exit(1)
    T, stL, dL, stR, dR, sol = out
    gmin = min(v for k, v in sol.items() if k[0] == 'g')
    for k in list(sol):
        if k[0] == 'g': sol[k] -= gmin
    print('left states', stL)
    print('wL', {(stL[k[1]], k[2]): v for k, v in sol.items() if k[0] == 'wL'})
    print('wR', {(stR[k[1]], k[2]): v for k, v in sol.items() if k[0] == 'wR'})
    print('g range', min(v for k, v in sol.items() if k[0] == 'g'), max(v for k, v in sol.items() if k[0] == 'g'))
    print('simcheck', simcheck(T, dL, dR, sol))
