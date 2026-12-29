import sys
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from test_pot import transitions
from gaps import gaps
from lp2 import split
import lp4
def farkas(T, nonneg, recs):
    names = sorted(set(k for a, b in T for k in list(a) + list(b)))
    idx = {k: i for i, k in enumerate(names)}
    A = np.zeros((len(T), len(names)))
    for r, (a, b) in enumerate(T):
        for k, v in a.items(): A[r, idx[k]] -= v
        for k, v in b.items(): A[r, idx[k]] += v
    free = [i for i, k in enumerate(names) if not nonneg(k)]
    nn = [i for i, k in enumerate(names) if nonneg(k)]
    # y >= 0, sum y = 1, A_free^T y = 0, -A_nn^T y <= 0
    Aeq = np.vstack([np.ones(len(T))] + [A[:, i] for i in free])
    beq = np.array([1.0] + [0.0] * len(free))
    Aub = np.array([-A[:, i] for i in nn]) if nn else None
    bub = np.zeros(len(nn)) if nn else None
    # sparse-ish: minimize max? just random objective to get a vertex
    res = linprog(np.random.rand(len(T)), A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * len(T), method='highs')
    if res.status != 0: print('no certificate', res.message); return
    y = res.x
    for r in np.argsort(-y):
        if y[r] < 1e-9: break
        L, R, m = recs[r]
        print('%.3f' % y[r], split(L)[0], gaps(R), '->', split(m[1])[0], gaps(m[2]), ' '.join(m[-1]))
if __name__ == '__main__':
    recs = list(transitions(int(sys.argv[1]), int(sys.argv[2])))
    T = [(lp4.feats(L, R), lp4.feats(m[1], m[2])) for L, R, m in recs]
    nonneg = lambda k: k in ('Gz', 'Gn', 'Gk', 'Rz', 'R1runcells') or k.startswith('Gc') or k.startswith('R1run')
    np.random.seed(0)
    farkas(T, nonneg, recs)
