import itertools, sys
import numpy as np
from scipy.optimize import linprog
from frec import strip
from ties import vcase
from orbit import split

def runs(V):
    out = []; i = 0
    while i < len(V):
        j = i
        while j < len(V) and V[j] == V[i]: j += 1
        out.append((V[i], j - i)); i = j
    return out

K = 8
def feats(V):
    """V = 111 w; features of w's 1-runs by length (capped), zero runs, plus |V|."""
    f = np.zeros(2 * K + 4)
    rs = runs(V)
    # the first run includes the wall; feature its length separately
    first = rs[0][1]
    f[2 * K] = first
    for idx, (s, L) in enumerate(rs[1:]):
        if s == 1:
            f[min(L, K) - 1] += 1
            if L > K: f[2 * K + 1] += L - K
        else:
            f[K + min(L, K) - 1] += 1
    f[2 * K + 2] = len(V)
    f[2 * K + 3] = 1 if V[:4] == [1, 1, 1, 0] else 0
    return f

N = int(sys.argv[1])
rows = []
for n in range(N + 1):
    for bits in itertools.product([0, 1], repeat=n):
        V = [1, 1, 1] + list(bits)
        if strip(V) != V or V == [1, 1, 1]: continue
        kind, V2 = vcase(V)
        if V2 is None: continue
        k, V3 = split(V2)
        rows.append(feats(V3) - feats(V))
A = np.array(rows); b = -np.ones(len(rows))
nf = A.shape[1]
res = linprog(np.ones(nf), A_ub=A, b_ub=b, bounds=[(0, None)] * nf + [], method='highs')
print(len(rows), res.status, res.message)
if res.status == 0:
    print(np.round(res.x, 3))
