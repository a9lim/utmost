#!/usr/bin/env python3
"""spanlp.py SPEC K: is there an additive potential, non-increasing at every step from every
configuration, with cell weights >= 1 off the blank continuation?  Side automata: far-end windows
of K cells (state = flag 'something nonblank read' + last K symbols read).  LP via HiGHS."""
import sys, itertools
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(2):
            c = row[3*s:3*s+3]
            T[q, s] = None if c[0] == '-' else (int(c[0]), 1 if c[1] == 'R' else -1, ord(c[2]) - 65)
    return T

def window_dfa(K):
    # state 0 = nothing nonblank read; others = tuple of last K symbols (most recent first)
    states = [None] + list(itertools.product((0, 1), repeat=K))
    idx = {s: i for i, s in enumerate(states)}
    def d(a, x):
        st = states[a]
        if st is None:
            if x == 0: return 0
            st = (0,) * K
        return idx[((x,) + st)[:K]]
    return len(states), d

def solve(spec, K, verbose=True):
    T = parse(spec); m = 4
    kL, dL = window_dfa(K); kR, dR = kL, dL
    nv = 0; var = {}
    def v(key):
        nonlocal nv
        if key not in var: var[key] = nv; nv += 1
        return var[key]
    for a in range(kL):
        for x in range(2): v(('wL', a, x))
    for b in range(kR):
        for x in range(2): v(('wR', b, x))
    for a in range(kL):
        for q in range(m):
            for s in range(2):
                for b in range(kR): v(('g', a, q, s, b))
    rows = []
    for a in range(kL):
        for q in range(m):
            for s in range(2):
                act = T[q, s]
                if act is None: continue
                w, d, q2 = act
                for b2 in range(kR):
                    for x in range(2):
                        if d == 1:
                            src = ('g', a, q, s, dR(b2, x)); dst = ('g', dL(a, w), q2, x, b2)
                            row = {v(('wL', a, w)): 1, v(('wR', b2, x)): -1}
                        else:
                            # here a plays a', b2 plays b
                            src = ('g', dL(a, x), q, s, b2); dst = ('g', a, q2, x, dR(b2, w))
                            row = {v(('wR', b2, w)): 1, v(('wL', a, x)): -1}
                        row[v(dst)] = row.get(v(dst), 0) + 1
                        row[v(src)] = row.get(v(src), 0) - 1
                        rows.append(row)
    A = lil_matrix((len(rows), nv)); 
    for i, r in enumerate(rows):
        for j, c in r.items():
            if c: A[i, j] = c
    bounds = [(None, None)] * nv
    for key, j in var.items():
        if key[0] in ('wL', 'wR'):
            bounds[j] = (0, 0) if (key[1] == 0 and key[2] == 0) else (1, None)
        else:
            bounds[j] = (-1000, 1000)
    c = np.zeros(nv)
    for key, j in var.items():
        if key[0] in ('wL', 'wR'): c[j] = 1
    res = linprog(c, A_ub=A.tocsr(), b_ub=np.zeros(len(rows)), bounds=bounds, method='highs')
    if verbose:
        print(spec, 'K=%d' % K, 'vars', nv, 'rows', len(rows), res.status, res.message[:60])
    return res, var

if __name__ == '__main__':
    spec = sys.argv[1]
    for K in map(int, sys.argv[2:]):
        solve(spec, K)
