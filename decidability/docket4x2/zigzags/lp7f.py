import sys
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from lp7 import feats
from lexlp import mat
from test_pot import transitions
from absw import absw
from mfut import fmt
K, loc = 4, 2
recs = list(transitions(6000, 12))
T = [(feats(L, R, K, loc), feats(m[1], m[2], K, loc)) for L, R, m in recs]
names = sorted(set(k for a, b in T for k in list(a) + list(b)))
A = mat(T, names).toarray()
# primal: A x <= 0, x_N = 1, x_count >= 0, x_local free (bounded ignored).
# Farkas: y >= 0 with y^T A_N > 0 (strictly) ... use: minimize sum y s.t. y^T A[:,free] = 0, y^T A[:,count] >= 0, y^T A[:,N] = 1
iN = names.index('N')
free = [i for i, k in enumerate(names) if '_' in k]
cnt = [i for i, k in enumerate(names) if '_' not in k and k != 'N']
Aeq = np.vstack([A[:, iN]] + [A[:, i] for i in free]); beq = np.array([1.0] + [0.0] * len(free))
Aub = -np.array([A[:, i] for i in cnt]); bub = np.zeros(len(cnt))
np.random.seed(1)
res = linprog(np.ones(len(T)), A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * len(T), method='highs')
print(res.status)
y = res.x
for r in np.argsort(-y):
    if y[r] < 1e-9: break
    L, R, m = recs[r]
    print('%.3f  %s  ->  %s   %s' % (y[r], fmt(*absw(L, R)), fmt(*absw(m[1], m[2])), ' '.join(m[-1])))
