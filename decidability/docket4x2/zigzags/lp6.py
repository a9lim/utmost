import sys, random, itertools
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw
from test_pot import transitions
def cnt_sub(w, pat):
    return sum(1 for i in range(len(w) - len(pat) + 1) if w[i:i+len(pat)] == pat)
def feats(L, R):
    w, h = absw(L, R)
    left, right = w[:h], w[h+1:]
    f = {'N': len(w)}
    for nm, part in (('l', left), ('r', right)):
        for k in range(1, 4):
            for pat in itertools.product([0, 1], repeat=k):
                f[nm + ''.join(map(str, pat))] = cnt_sub(part, list(pat))
    s0 = 0
    while s0 < len(w) and w[s0] == 0: s0 += 1
    f['s0'] = s0
    return f
if __name__ == "__main__":
    recs = list(transitions(int(sys.argv[1]), int(sys.argv[2])))
    T = [(feats(L, R), feats(m[1], m[2])) for L, R, m in recs]
    names = sorted(set(k for a, b in T for k in list(a) + list(b)))
    idx = {k: i for i, k in enumerate(names)}
    A = np.zeros((len(T), len(names)))
    for r, (a, b) in enumerate(T):
        for k, v in a.items(): A[r, idx[k]] -= v
        for k, v in b.items(): A[r, idx[k]] += v
    bounds = [((1, 1) if k == 'N' else (0, None)) for k in names]
    res = linprog(np.ones(len(names)), A_ub=A, b_ub=np.zeros(len(T)), bounds=bounds, method='highs')
    print(len(T), res.status, res.message[:60])
    if res.status == 0:
        for k, v in zip(names, res.x):
            if abs(v) > 1e-9: print('  %-8s %8.3f' % (k, v))
