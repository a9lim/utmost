import sys, random, itertools
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack, identity
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw
from lp6 import cnt_sub
from test_pot import transitions
def feats(L, R, K=3, loc=2):
    w, h = absw(L, R)
    left, right = w[:h], w[h+1:]
    f = {}
    for nm, part in (('l', left), ('r', right), ('w', w)):
        for k in range(1, K + 1):
            for pat in itertools.product([0, 1], repeat=k):
                f['%s%s' % (nm, ''.join(map(str, pat)))] = cnt_sub(part, list(pat))
    s0 = 0
    while s0 < len(w) and w[s0] == 0: s0 += 1
    f['s0'] = s0
    for i in range(loc):
        f['L%d_%s' % (i, left[-1 - i] if i < len(left) else 'b')] = 1
        f['R%d_%s' % (i, right[i] if i < len(right) else 'e')] = 1
    return f
def mat(T, names):
    idx = {k: i for i, k in enumerate(names)}
    rows, cols, vals = [], [], []
    for r, (a, b) in enumerate(T):
        d = {}
        for k, v in a.items(): d[k] = d.get(k, 0) - v
        for k, v in b.items(): d[k] = d.get(k, 0) + v
        for k, v in d.items():
            if v: rows.append(r); cols.append(idx[k]); vals.append(v)
    return csr_matrix((vals, (rows, cols)), shape=(len(T), len(names)))
def stage(T, names):
    A = mat(T, names); n = len(names); m = len(T)
    # variables: weights (n), t (m). A w + t <= 0 ; maximize sum t
    Aub = hstack([A, identity(m)])
    bounds = [((-1000, 1000) if k[0] in 'LR' and '_' in k else (0, 1000)) for k in names] + [(0, 1)] * m
    c = np.concatenate([np.zeros(n), -np.ones(m)])
    res = linprog(c, A_ub=Aub, b_ub=np.zeros(m), bounds=bounds, method='highs')
    return res.x[:n], res.x[n:]
if __name__ == '__main__':
    recs = list(transitions(int(sys.argv[1]), int(sys.argv[2])))
    T = [(feats(L, R), feats(m[1], m[2])) for L, R, m in recs]
    names = sorted(set(k for a, b in T for k in list(a) + list(b)))
    level = 0
    while T and level < 5:
        w, t = stage(T, names)
        strict = t > 1e-6
        print('level', level, len(T), 'strict', strict.sum())
        for k, v in zip(names, w):
            if abs(v) > 1e-6: print('   %-8s %7.3f' % (k, v))
        if strict.sum() == 0: break
        T = [T[i] for i in range(len(T)) if not strict[i]]
        level += 1
