import sys, random
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from lp2 import collect
def solve(T, nonneg):
    names = sorted(set(k for a, b, _ in T for k in list(a) + list(b)))
    idx = {k: i for i, k in enumerate(names)}
    A = np.zeros((len(T), len(names)))
    for r, (a, b, _) in enumerate(T):
        for k, v in a.items(): A[r, idx[k]] -= v
        for k, v in b.items(): A[r, idx[k]] += v
    nv = len(names)
    # w = p - m ; for nonneg names force m = 0
    bounds = []
    for k in names:
        bounds.append((0, None))
    for k in names:
        bounds.append((0, 0) if nonneg(k) else (0, None))
    c = np.ones(2 * nv)
    res = linprog(c, A_ub=np.hstack([A, -A]), b_ub=-np.ones(len(T)), bounds=bounds, method='highs')
    return res, names
if __name__ == '__main__':
    opts = {'strip': '--strip' in sys.argv}
    T = collect(int(sys.argv[1]), int(sys.argv[2]), 1, opts)
    nonneg = lambda k: ('_' not in k) or k.startswith('Gc') or k.startswith('Rc')
    res, names = solve(T, nonneg)
    print(len(T), 'transitions', res.status, res.message[:60])
    if res.status == 0:
        w = res.x[:len(names)] - res.x[len(names):]
        for k, v in zip(names, w):
            if abs(v) > 1e-9: print('  %-10s %8.3f' % (k, v))
