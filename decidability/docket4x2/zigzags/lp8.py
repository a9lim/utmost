import sys, itertools
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from decomp import records, parse_tokens
from fuel import wgaps
from lp6 import cnt_sub
from lexlp import mat
def pats(nm, part, K):
    f = {}
    for k in range(1, K + 1):
        for pat in itertools.product([0, 1], repeat=k):
            f[nm + ''.join(map(str, pat))] = cnt_sub(part, list(pat))
    return f
def feats(w, h, p, tk, K=3):
    last = tk.split()[-1]
    hi = h + (1 if last == 't1' else 0)
    F = w[:max(p - 1, 0)]; T = w[p + 2:hi]; R = w[hi:] if last == 't1' else w[h + 1:]
    n00, n010 = parse_tokens(T)
    f = {'N': len(w), 'T00': n00, 'T010': n010}
    f.update(pats('F', F, K)); f.update(pats('R', R, K))
    gF = wgaps(F + [1])
    for k in range(0, 4): f['Fg%d' % k] = sum(max(0, x - k) for x in gF)
    gR = wgaps([1] + R)[1:]
    for k in range(0, 4): f['Rg%d' % k] = sum(max(0, x - k) for x in gR)
    f['t1'] = 1 if last == 't1' else 0
    return f
if __name__ == '__main__':
    recs = list(records(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])))
    T = [(feats(*a), feats(*b)) for a, b in recs]
    names = sorted(set(k for a, b in T for k in list(a) + list(b)))
    A = mat(T, names)
    bounds = [((1, 1) if k == 'N' else (-30, 30) if k == 't1' else (0, 50)) for k in names]
    res = linprog(np.array([0 if k in ('N', 't1') else 1.0 for k in names]), A_ub=A, b_ub=np.zeros(len(T)), bounds=bounds, method='highs')
    print(len(T), res.status, res.message[:40])
    if res.status == 0:
        for k, v in zip(names, res.x):
            if abs(v) > 1e-6: print('   %-8s %7.3f' % (k, v))
