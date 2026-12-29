import sys, itertools
import numpy as np
from scipy.optimize import linprog
from s4iter import step, trim
K = int(sys.argv[2]) if len(sys.argv) > 2 else 3
def feats(r):
    # counts of factors of length 1..K of r padded with K-1 blanks on the far side and a marker '2' on the near side
    w = [2] * (K - 1) + list(r) + [0] * (K - 1)
    f = {}
    for k in range(1, K + 1):
        for i in range(len(w) - k + 1):
            key = tuple(w[i:i + k])
            if all(x == 0 for x in key) or all(x == 2 for x in key): continue
            f[key] = f.get(key, 0) + 1
    f[('len',)] = len(r)
    return f
N = int(sys.argv[1])
rows = []; keys = set()
for n in range(0, N + 1):
    for bits in itertools.product([0, 1], repeat=n):
        if bits and bits[-1] == 0: continue
        r = tuple(bits)
        s = step(list(r))
        if s[0] != 'ok': continue
        r2 = trim(s[1])
        if r2 in [(1, 1, 1), (1, 0, 0, 1)] and r in [(1, 1, 1), (1, 0, 0, 1)]: continue
        f1, f2 = feats(r), feats(r2)
        rows.append((f1, f2)); keys |= set(f1) | set(f2)
keys = sorted(keys, key=str); idx = {k: i for i, k in enumerate(keys)}
A = np.zeros((len(rows), len(keys))); b = -np.ones(len(rows))
for j, (f1, f2) in enumerate(rows):
    for k, v in f2.items(): A[j, idx[k]] += v
    for k, v in f1.items(): A[j, idx[k]] -= v
# mu(r2) - mu(r) <= -1 ; weights bounded
res = linprog(np.zeros(len(keys)), A_ub=A, b_ub=b, bounds=[(-50, 50)] * len(keys), method='highs')
print(res.status, res.message, len(rows), 'constraints', len(keys), 'features')
if res.status == 0:
    for k, v in zip(keys, res.x):
        if abs(v) > 1e-6: print(k, round(v, 3))
