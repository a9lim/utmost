#!/usr/bin/env python3
"""lpcheck.py RANK N [STRIP]: is there one linear level in vmeasure.py's features (len, ones,
bigrams, trigrams at weight >= 0; one-hots of the first 1-4 cells free), after the strip u*, that
falls on every visit pair from every exempt word of up to N cells? The exhaustive version of
vmeasure's first LP (vcheck.py's runs). Prints the solution or the infeasibility, and, if
feasible, the weights in full."""
import os, sys
from itertools import product
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from vcheck import M, run, start, fmap, HERE, strip, feats

rk = sys.argv[1].lstrip('#'); N = int(sys.argv[2])
m, p, u, wt = M[rk]
if len(sys.argv) > 3: u = sys.argv[3]
tm = fmap.parse(m); pat = fmap.Pat(p)
closed = [fmap.Pat(l.strip()) for l in open(os.path.join(HERE, m + '.closed')) if l.strip()]
pairs = set()
for n in range(N + 1):
    for ws in product('01', repeat=n):
        tape, pos = start(pat, ''.join(ws))
        e, vis = run(tm, pat, closed, min(pat.states), tape, pos, 200000)
        for x, y in zip(vis, vis[1:]):
            pairs.add((strip(x, u), strip(y, u)))
keys = {}
rows = []
for x, y in sorted(pairs):
    fx, fy = feats(x), feats(y)
    for k in list(fx) + list(fy): keys.setdefault(k, len(keys))
for x, y in sorted(pairs):
    fx, fy = feats(x), feats(y)
    r = [0.0] * len(keys)
    for k, v in fx.items(): r[keys[k]] += v
    for k, v in fy.items(): r[keys[k]] -= v
    rows.append(r)
names = list(keys)
onehot = [k.startswith('pre') for k in names]
D = np.array(rows)
res = linprog(np.array([0 if o else 1e-4 for o in onehot]), A_ub=csr_matrix(-D), b_ub=-np.ones(len(D)),
              bounds=[(None, None) if o else (0, None) for o in onehot], method='highs')
print('#%s strip (%s)*, words <= %d: %d distinct stripped pairs, %d features: %s' % (
    rk, u, N, len(rows), len(names), 'one level FOUND' if res.status == 0 else 'no single level (status %d)' % res.status))
if res.status == 0:
    print('  ' + ', '.join('%s %.4g' % (nm, x) for nm, x in sorted(zip(names, res.x), key=lambda t: -abs(t[1])) if abs(x) > 1e-7))
