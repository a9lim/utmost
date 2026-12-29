#!/usr/bin/env python3
"""spanlp3.py SPEC P FEATS...: spanlp2's LP with a ghost of position mod P: a cell's weight also
depends on its absolute position mod P, and a class's number on the head's position mod P
(Yokoyama's ghost automata, for the cyclic group). Least total slack."""
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, hstack, identity
import spanlp2

def solve(spec, P, feats):
    T = spanlp2.parse(spec); m = 4
    stL, dL = spanlp2.make_dfa(feats); stR, dR = stL, dL
    kL = kR = len(stL)
    var = {}
    def v(key):
        if key not in var: var[key] = len(var)
        return var[key]
    rows = []
    for a in range(kL):
        for q in range(m):
            for s in range(2):
                act = T[q, s]
                if act is None: continue
                w, d, q2 = act
                for b2 in range(kR):
                    for x in range(2):
                        for h in range(P):
                            if d == 1:
                                src = ('g', a, q, s, dR(b2, x), h); dst = ('g', dL(a, w), q2, x, b2, (h + 1) % P)
                                gain = ('wL', a, h, w); loss = ('wR', b2, (h + 1) % P, x)
                            else:
                                src = ('g', dL(a, x), q, s, b2, h); dst = ('g', a, q2, x, dR(b2, w), (h - 1) % P)
                                gain = ('wR', b2, h, w); loss = ('wL', a, (h - 1) % P, x)
                            row = {}
                            for key, c in ((gain, 1), (loss, -1), (dst, 1), (src, -1)):
                                row[v(key)] = row.get(v(key), 0) + c
                            rows.append(row)
    nv, nr = len(var), len(rows)
    A = lil_matrix((nr, nv))
    for i, r in enumerate(rows):
        for j, c in r.items():
            if c: A[i, j] += c
    Afull = hstack([A.tocsr(), -identity(nr)])
    bounds = []
    for key in sorted(var, key=var.get):
        if key[0] in ('wL', 'wR'):
            bounds.append((0, 0) if (key[1] == 0 and key[3] == 0) else (1, None))
        else:
            bounds.append((-10000, 10000))
    bounds += [(0, None)] * nr
    c = np.concatenate([np.zeros(nv), np.ones(nr)])
    res = linprog(c, A_ub=Afull, b_ub=np.zeros(nr), bounds=bounds, method='highs')
    return res.fun

if __name__ == '__main__':
    spec, P = sys.argv[1], int(sys.argv[2])
    for fs in sys.argv[3:]:
        print(spec, 'P=%d' % P, fs, 'slack %.3f' % solve(spec, P, fs.split(',')), flush=True)
