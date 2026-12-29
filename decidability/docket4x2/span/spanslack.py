#!/usr/bin/env python3
"""spanslack.py SPEC K: the LP of spanlp.py with a slack on every step, minimising the total
slack: the steps that keep slack are where no potential of this shape can be non-increasing."""
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, hstack, identity
import spanlp

def describe(key, K):
    return key

spec = sys.argv[1]; K = int(sys.argv[2])
T = spanlp.parse(spec); m = 4
kL, dL = spanlp.window_dfa(K); kR, dR = kL, dL
import itertools
states = [None] + list(itertools.product((0, 1), repeat=K))
def sname(a, side):
    st = states[a]
    if st is None: return '0^inf'
    s = ''.join(map(str, st))
    return ('..' + s[::-1]) if side == 'L' else (s + '..')
var = {}; nv = 0
def v(key):
    global nv
    if key not in var: var[key] = nv; nv += 1
    return var[key]
rows = []; labels = []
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
                        lab = '%s %c[%d] %d%s  -> R' % (sname(a, 'L'), 65+q, s, x, sname(b2, 'R'))
                    else:
                        src = ('g', dL(a, x), q, s, b2); dst = ('g', a, q2, x, dR(b2, w))
                        row = {v(('wR', b2, w)): 1, v(('wL', a, x)): -1}
                        lab = '%s%d %c[%d] %s  -> L' % (sname(a, 'L'), x, 65+q, s, sname(b2, 'R'))
                    row[v(dst)] = row.get(v(dst), 0) + 1
                    row[v(src)] = row.get(v(src), 0) - 1
                    rows.append(row); labels.append(lab)
A = lil_matrix((len(rows), nv))
for i, r in enumerate(rows):
    for j, c in r.items():
        if c: A[i, j] = c
nr = len(rows)
Afull = hstack([A.tocsr(), -identity(nr)])
bounds = []
for key in sorted(var, key=var.get):
    if key[0] in ('wL', 'wR'):
        bounds.append((0, 0) if (key[1] == 0 and key[2] == 0) else (1, None))
    else:
        bounds.append((-1000, 1000))
bounds += [(0, None)] * nr
c = np.concatenate([np.zeros(nv), np.ones(nr)])
res = linprog(c, A_ub=Afull, b_ub=np.zeros(nr), bounds=bounds, method='highs')
print('total slack', res.fun)
sl = res.x[nv:]
for i in np.argsort(-sl)[:40]:
    if sl[i] > 1e-7: print('%.3f  %s' % (sl[i], labels[i]))
