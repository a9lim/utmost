#!/usr/bin/env python3
"""spanlp2.py SPEC FEATURES...: the LP of spanlp.py over far-end side automata that are products
of features (each side the same, read from the far end toward the head):
  wK   the last K symbols read          cP  cells read since the first nonblank, mod P
  rP   current run of 1s, mod P (capped at P if P<0... plain mod)   zP current run of 0s mod P
  bP   current run of 1s, capped at P   yP  current run of 0s capped at P
Minimises total slack; prints the steps that keep slack."""
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, hstack, identity

def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(2):
            c = row[3*s:3*s+3]
            T[q, s] = None if c[0] == '-' else (int(c[0]), 1 if c[1] == 'R' else -1, ord(c[2]) - 65)
    return T

def make_dfa(feats):
    def init():
        return None
    def step(st, x):
        if st is None:
            if x == 0: return None
            st = tuple(f0(f) for f in feats)
        return tuple(fs(f, v, x) for f, v in zip(feats, st))
    def f0(f):
        k, p = f[0], int(f[1:])
        return {'w': (0,) * p, 'c': 0, 'r': 0, 'z': 0, 'b': 0, 'y': 0}[k]
    def fs(f, v, x):
        k, p = f[0], int(f[1:])
        if k == 'w': return ((x,) + v)[:p]
        if k == 'c': return (v + 1) % p
        if k == 'r': return (v + 1) % p if x == 1 else 0
        if k == 'z': return (v + 1) % p if x == 0 else 0
        if k == 'b': return min(v + 1, p) if x == 1 else 0
        if k == 'y': return min(v + 1, p) if x == 0 else 0
    states = [None]; idx = {None: 0}; trans = {}
    i = 0
    while i < len(states):
        for x in (0, 1):
            t = step(states[i], x)
            if t not in idx: idx[t] = len(states); states.append(t)
            trans[i, x] = idx[t]
        i += 1
    return states, (lambda a, x: trans[a, x])

def build(spec, featsL, featsR):
    T = parse(spec); m = 4
    stL, dL = make_dfa(featsL); stR, dR = make_dfa(featsR)
    kL, kR = len(stL), len(stR)
    var = {}
    def v(key):
        if key not in var: var[key] = len(var)
        return var[key]
    for a in range(kL):
        for x in range(2): v(('wL', a, x))
    for b in range(kR):
        for x in range(2): v(('wR', b, x))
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
                            row = {v(('wL', a, w)): 1}
                            row[v(('wR', b2, x))] = row.get(v(('wR', b2, x)), 0) - 1
                            lab = ('R', a, q, s, x, b2)
                        else:
                            src = ('g', dL(a, x), q, s, b2); dst = ('g', a, q2, x, dR(b2, w))
                            row = {v(('wR', b2, w)): 1}
                            row[v(('wL', a, x))] = row.get(v(('wL', a, x)), 0) - 1
                            lab = ('L', a, x, q, s, b2)
                        row[v(dst)] = row.get(v(dst), 0) + 1
                        row[v(src)] = row.get(v(src), 0) - 1
                        rows.append(row); labels.append(lab)
    return T, stL, dL, stR, dR, var, rows, labels

def solve(spec, featsL, featsR, show=10):
    T, stL, dL, stR, dR, var, rows, labels = build(spec, featsL, featsR)
    nv = len(var); nr = len(rows)
    A = lil_matrix((nr, nv))
    for i, r in enumerate(rows):
        for j, c in r.items():
            if c: A[i, j] += c
    Afull = hstack([A.tocsr(), -identity(nr)])
    bounds = []
    for key in sorted(var, key=var.get):
        if key[0] in ('wL', 'wR'):
            bounds.append((0, 0) if (key[1] == 0 and key[2] == 0) else (1, None))
        else:
            bounds.append((-10000, 10000))
    bounds += [(0, None)] * nr
    c = np.concatenate([np.zeros(nv), np.ones(nr)])
    res = linprog(c, A_ub=Afull, b_ub=np.zeros(nr), bounds=bounds, method='highs')
    print(spec, featsL, featsR, 'states', len(stL), len(stR), 'rows', nr, 'slack %.3f' % res.fun)
    sl = res.x[nv:]
    for i in np.argsort(-sl)[:show]:
        if sl[i] > 1e-7: print('   %.3f %s' % (sl[i], labels[i]))
    return res

if __name__ == '__main__':
    spec = sys.argv[1]
    a = sys.argv[2:]
    if '|' in a:
        i = a.index('|'); solve(spec, a[:i], a[i+1:])
    else:
        solve(spec, a, a)
