"""#5: an additive potential over the visit map. Phi(gs) = W1[g1] + sum W[g_i] (i >= 2), W >= 0;
find the least (sum) W with Phi(out) <= Phi(in) - 1 on every observed visit. lp5.py LEN.
Few lane, 4x2-few.md section 5."""
import itertools, sys
import numpy as np
from scipy.optimize import linprog
from pass5 import onepass, gaps
L = int(sys.argv[1])
trans = set()
for n in range(L + 1):
    for bits in itertools.product('01', repeat=n):
        r = ''.join(bits)
        if r and r[-1] == '0':
            continue
        o, nr, sh, t = onepass(r + '000', 20000)
        if o == 'ret':
            trans.add((tuple(gaps(r)), tuple(gaps(nr))))
G = max(max(a + b, default=0) for a, b in trans) + 1
print(len(trans), 'visits, gaps up to', G - 1)
nv = 2 * G  # W1[0..G-1], W[0..G-1]
def vec(gs):
    v = np.zeros(nv)
    if gs:
        v[gs[0]] += 1
        for g in gs[1:]:
            v[G + g] += 1
    return v
A, b = [], []
for a, c in trans:
    A.append(vec(c) - vec(a)); b.append(-1)
res = linprog(np.ones(nv), A_ub=np.array(A), b_ub=np.array(b), bounds=[(0, None)] * nv, method='highs')
print(res.status, res.message)
if res.status == 0:
    x = res.x
    print('W1', [round(v, 2) for v in x[:G]])
    print('W ', [round(v, 2) for v in x[G:]])
