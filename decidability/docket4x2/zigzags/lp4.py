import sys, random
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23, strip
from gaps import gaps
from lp2 import split
from test_pot import strip_inert, transitions
K = 4
def runs(l):
    l = strip(l); out = []; i = 0
    while i < len(l):
        j = i
        while j < len(l) and l[j] == l[i]: j += 1
        out.append((l[i], j - i)); i = j
    return out
def feats(L, R):
    G, nb = split(L)
    Gs, k = strip_inert(G)
    f = {'Gk': k, 'Gz': sum(Gs), 'Gn': len(Gs)}
    for j in range(2):
        v = min(Gs[j], K) if j < len(Gs) else 'e'
        f['G%d_%s' % (j, v)] = 1
    for i, g in enumerate(Gs):
        if i >= 2: f['Gc_%d' % min(g, K)] = f.get('Gc_%d' % min(g, K), 0) + 1
    gr = gaps(R)
    f['Rz'] = sum(gr)
    for s, ln in runs(R):
        if s == 1:
            key = 'R1run_%d' % min(ln, 3)
            f[key] = f.get(key, 0) + 1
            if ln >= 3: f['R1runcells'] = f.get('R1runcells', 0) + ln
    for j in range(3):
        v = min(gr[j], K) if j < len(gr) else 'e'
        f['R%d_%s' % (j, v)] = 1
    return f
def solve(T, nonneg):
    names = sorted(set(k for a, b in T for k in list(a) + list(b)))
    idx = {k: i for i, k in enumerate(names)}
    A = np.zeros((len(T), len(names)))
    for r, (a, b) in enumerate(T):
        for k, v in a.items(): A[r, idx[k]] -= v
        for k, v in b.items(): A[r, idx[k]] += v
    nv = len(names)
    bounds = [(0, None)] * nv + [((0, 0) if nonneg(k) else (0, None)) for k in names]
    res = linprog(np.ones(2 * nv), A_ub=np.hstack([A, -A]), b_ub=-np.ones(len(T)), bounds=bounds, method='highs')
    return res, names
if __name__ == '__main__':
    T = [(feats(L, R), feats(m[1], m[2])) for L, R, m in transitions(int(sys.argv[1]), int(sys.argv[2]))]
    nonneg = lambda k: k in ('Gz', 'Gn', 'Gk', 'Rz', 'R1runcells') or k.startswith('Gc') or k.startswith('R1run')
    res, names = solve(T, nonneg)
    print(len(T), res.status, res.message[:50])
    if res.status == 0:
        w = res.x[:len(names)] - res.x[len(names):]
        for k, v in zip(names, w):
            if abs(v) > 1e-9: print('  %-12s %8.3f' % (k, v))
