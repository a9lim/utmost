import sys, random
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23, strip
from qstat import inQ
from gaps import gaps

K = 4
def feats(L, R):
    gl = gaps(L); gr = gaps(R)
    f = {}
    f['Lz'] = sum(gl); f['Lo'] = len(gl)
    f['Lbar'] = sum(1 for i, g in enumerate(gl) if i >= 1 and g == 0)
    for j in range(2):
        v = min(gl[j], K) if j < len(gl) else 'inf'
        f['Lg%d_%s' % (j, v)] = 1
    for i, g in enumerate(gl):
        if i >= 2 and g > 0: f['Lc_%d' % min(g, K)] = f.get('Lc_%d' % min(g, K), 0) + 1
    f['Rz'] = sum(gr); f['Ro'] = len(gr)
    f['Rw'] = sum(1 for g in gr[1:] if g == 0)
    for j in range(2):
        v = min(gr[j], K) if j < len(gr) else 'inf'
        f['Rg%d_%s' % (j, v)] = 1
    for i, g in enumerate(gr):
        if i >= 2 and g > 0: f['Rc_%d' % min(g, K)] = f.get('Rc_%d' % min(g, K), 0) + 1
    return f

def collect(N, n, seed):
    random.seed(seed)
    T = []
    for t in range(N):
        L = [random.randint(0, 1) for _ in range(random.randint(1, n))]
        R = [0] + [random.randint(0, 1) for _ in range(random.randint(0, n))]
        while not inQ(L):
            m = cycle23(L, R)
            if m[0] != 'A': break
            T.append((feats(L, R), feats(m[1], m[2]), (L, R)))
            L, R = m[1], m[2]
    return T

if __name__ == '__main__':
    T = collect(int(sys.argv[1]), int(sys.argv[2]), 1)
    names = sorted(set(k for a, b, _ in T for k in list(a) + list(b)))
    idx = {k: i for i, k in enumerate(names)}
    A = []; 
    for a, b, _ in T:
        row = np.zeros(len(names))
        for k, v in a.items(): row[idx[k]] -= v
        for k, v in b.items(): row[idx[k]] += v
        A.append(row)   # Phi(next) - Phi(cur) <= -1
    A = np.array(A); bnd = -np.ones(len(A))
    # minimize sum of |w| via split
    nv = len(names)
    c = np.ones(2 * nv)
    AA = np.hstack([A, -A])
    res = linprog(c, A_ub=AA, b_ub=bnd, bounds=[(0, None)] * (2 * nv), method='highs')
    print(len(T), 'transitions', res.status, res.message)
    if res.status == 0:
        w = res.x[:nv] - res.x[nv:]
        for k, v in zip(names, w):
            if abs(v) > 1e-9: print('  %-10s %8.3f' % (k, v))
