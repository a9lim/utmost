import sys
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from lp6 import feats
from test_pot import transitions
def solve(T, names, obj=None):
    idx = {k: i for i, k in enumerate(names)}
    A = np.zeros((len(T), len(names)))
    for r, (a, b) in enumerate(T):
        for k, v in a.items(): A[r, idx[k]] -= v
        for k, v in b.items(): A[r, idx[k]] += v
    bounds = [((1, 1) if k == 'N' else (0, None)) for k in names]
    c = np.ones(len(names)) if obj is None else obj
    return linprog(c, A_ub=A, b_ub=np.zeros(len(T)), bounds=bounds, method='highs')
