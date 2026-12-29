import sys, random, itertools
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from absw import absw
from lp6 import cnt_sub
from test_pot import transitions
from lexlp import mat
def feats(L, R, K=4, loc=3):
    w, h = absw(L, R)
    f = {'N': len(w)}
    ww = [2, 2] + w + [0, 0, 0]  # 2 = barrier marker; pad blanks
    for k in range(1, K + 1):
        for pat in itertools.product([0, 1], repeat=k):
            f['w' + ''.join(map(str, pat))] = cnt_sub(w, list(pat))
    for i in range(loc):
        x = h - 1 - i
        f['L%d_%s' % (i, w[x] if x >= 0 else 'b')] = 1
        y = h + 1 + i
        f['R%d_%s' % (i, w[y] if y < len(w) else 'e')] = 1
    # right end local
    f['E_' + ''.join(map(str, w[-3:]))] = 1
    return f
def solve(T, names):
    A = mat(T, names)
    bounds = [((1, 1) if k == 'N' else (-30, 30) if '_' in k else (0, 30)) for k in names]
    c = np.array([0 if '_' in k else 1.0 for k in names])
    return linprog(c, A_ub=A, b_ub=np.zeros(len(T)), bounds=bounds, method='highs')
if __name__ == '__main__':
    K, loc = int(sys.argv[3]), int(sys.argv[4])
    recs = list(transitions(int(sys.argv[1]), int(sys.argv[2])))
    T = [(feats(L, R, K, loc), feats(m[1], m[2], K, loc)) for L, R, m in recs]
    names = sorted(set(k for a, b in T for k in list(a) + list(b)))
    res = solve(T, names)
    print(len(T), len(names), res.status, res.message[:40])
    if res.status == 0:
        for k, v in zip(names, res.x):
            if abs(v) > 1e-6: print('   %-8s %7.3f' % (k, v))
