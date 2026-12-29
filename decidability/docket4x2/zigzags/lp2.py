import sys, random
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23, strip
from gaps import gaps

K = 4
def split(L):
    gl = gaps(L)
    b = None
    for i in range(1, len(gl)):
        if gl[i] == 0: b = i; break
    if b is None: return None, 0
    nb = sum(1 for i in range(1, len(gl)) if gl[i] == 0)
    return gl[:b], nb

def feats(L, R, opts):
    G, nb = split(L)
    gr = gaps(R)
    f = {}
    # inert prefix of G: (1, 2^k)
    k = 0
    if opts.get('strip') and len(G) >= 1 and G[0] == 1:
        j = 1
        while j < len(G) and G[j] == 2: j += 1
        k = j - 1
        Gs = [G[0]] + G[j:]
    else:
        Gs = G
    f['Gk'] = k
    f['Gz'] = sum(Gs); f['Gn'] = len(Gs)
    for j in range(3):
        v = min(Gs[j], K) if j < len(Gs) else 'e'
        f['G%d_%s' % (j, v)] = 1
    for i, g in enumerate(Gs):
        if i >= 3: f['Gc_%d' % min(g, K)] = f.get('Gc_%d' % min(g, K), 0) + 1
    f['Rz'] = sum(gr); f['Rn'] = len(gr)
    f['Rw'] = sum(1 for g in gr[1:] if g == 0)
    for j in range(3):
        v = min(gr[j], K) if j < len(gr) else 'e'
        f['R%d_%s' % (j, v)] = 1
    for i, g in enumerate(gr):
        if i >= 3: f['Rc_%d' % min(g, K)] = f.get('Rc_%d' % min(g, K), 0) + 1
    return f, nb

def collect(N, n, seed, opts):
    random.seed(seed)
    T = []
    for t in range(N):
        L = [random.randint(0, 1) for _ in range(random.randint(1, n))]
        R = [random.randint(0, 1) for _ in range(random.randint(0, n))]
        while True:
            G, nb = split(L)
            if G is None: break
            m = cycle23(L, R)
            if m[0] != 'A': break
            G2, nb2 = split(m[1])
            if G2 is not None and nb2 == nb:
                T.append((feats(L, R, opts)[0], feats(m[1], m[2], opts)[0], (L, R, m)))
            L, R = m[1], m[2]
    return T

def solve(T):
    names = sorted(set(k for a, b, _ in T for k in list(a) + list(b)))
    idx = {k: i for i, k in enumerate(names)}
    A = []
    for a, b, _ in T:
        row = np.zeros(len(names))
        for k, v in a.items(): row[idx[k]] -= v
        for k, v in b.items(): row[idx[k]] += v
        A.append(row)
    A = np.array(A); bnd = -np.ones(len(A))
    nv = len(names)
    c = np.ones(2 * nv)
    res = linprog(c, A_ub=np.hstack([A, -A]), b_ub=bnd, bounds=[(0, None)] * (2 * nv), method='highs')
    return res, names

if __name__ == '__main__':
    opts = {'strip': '--strip' in sys.argv}
    T = collect(int(sys.argv[1]), int(sys.argv[2]), 1, opts)
    res, names = solve(T)
    print(len(T), 'transitions', res.status, res.message[:60])
    if res.status == 0:
        w = res.x[:len(names)] - res.x[len(names):]
        for k, v in zip(names, w):
            if abs(v) > 1e-9: print('  %-10s %8.3f' % (k, v))
