# find Psi = sum_c w_c * count_c + local indicators, w_c >= 1, non-increasing per cycle (fixed nb)
import sys, random
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from gaps import gaps
from lp2 import split
from test_pot import transitions
def parts(L, R):
    G, nb = split(L)
    cut = sum(G) + len(G)  # L cells before the barrier's first 1... G gaps then their 1s; last 1 is barrier's first
    Lp = L[:cut - 1] if cut >= 1 else []   # exclude barrier 1s
    Rp = list(R)
    while Rp and Rp[-1] == 0: Rp.pop()
    return Lp, Rp
def feats(L, R, loc):
    Lp, Rp = parts(L, R)
    f = {'ZL': Lp.count(0), 'OL': Lp.count(1), 'ZR': Rp.count(0), 'OR': Rp.count(1)}
    for i in range(loc):
        f['l%d_%s' % (i, Lp[i] if i < len(Lp) else 'b')] = 1
        f['r%d_%s' % (i, Rp[i] if i < len(Rp) else 'e')] = 1
    return f
recs = list(transitions(int(sys.argv[1]), int(sys.argv[2])))
loc = int(sys.argv[3])
T = [(feats(L, R, loc), feats(m[1], m[2], loc)) for L, R, m in recs]
names = sorted(set(k for a, b in T for k in list(a) + list(b)))
idx = {k: i for i, k in enumerate(names)}
A = np.zeros((len(T), len(names)))
for r, (a, b) in enumerate(T):
    for k, v in a.items(): A[r, idx[k]] -= v
    for k, v in b.items(): A[r, idx[k]] += v
counts = ('ZL', 'OL', 'ZR', 'OR')
bounds = [((1, None) if k in counts else (-50, 50)) for k in names]
c = np.array([1.0 if k in counts else 0 for k in names])
res = linprog(c, A_ub=A, b_ub=np.zeros(len(T)), bounds=bounds, method='highs')
print(len(T), res.status, res.message[:60])
if res.status == 0:
    for k, v in zip(names, res.x):
        if abs(v) > 1e-9: print('  %-8s %8.3f' % (k, v))
