import sys, itertools
import numpy as np
from scipy.optimize import linprog
from s4iter import step, trim
def fullparse(r):
    """Greedy parse of the whole word into tokens: ('B',a), ('Z',), ('T',b); ends with ('end',kind)."""
    R = list(r) + [0] * 12; i = 0; toks = []
    while True:
        if i >= len(r) and all(x == 0 for x in R[i:]): toks.append(('end', 'blank')); return toks
        w = R[i:i + 3]
        if w == [0, 0, 0]: toks.append(('Z',)); i += 3; continue
        if w == [0, 1, 0]: toks.append(('B', 0)); i += 3; continue
        if R[i] == 1:
            a = 0
            while R[i + a] == 1: a += 1
            if i + a >= len(R) - 3: R += [0] * 12
            nxt = R[i + a:i + a + 3]
            if nxt[:2] == [0, 0]: toks.append(('T', a, i + a + 2 > len(r))); i += a + 2; continue
            if nxt == [0, 1, 0]: toks.append(('B', a)); i += a + 3; continue
            toks.append(('end', 'stuck')); return toks
        toks.append(('end', 'stuck')); return toks
A_MAX = 5
def feats(r):
    f = {}
    toks = fullparse(r)
    seg = 0
    for t in toks:
        if t[0] == 'B':
            k = ('B', min(t[1], A_MAX), seg); f[k] = f.get(k, 0) + 1
            f[('Ba', seg)] = f.get(('Ba', seg), 0) + t[1]
        elif t[0] == 'Z': k = ('Z', seg); f[k] = f.get(k, 0) + 1
        elif t[0] == 'T':
            k = ('T', min(t[1], A_MAX), t[2], seg); f[k] = f.get(k, 0) + 1
            f[('Tb', seg)] = f.get(('Tb', seg), 0) + t[1]
            seg = min(seg + 1, 1)
        else: f[('end', t[1], seg)] = 1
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
        if r in [(1, 1, 1), (1, 0, 0, 1)] and r2 in [(1, 1, 1), (1, 0, 0, 1)]: continue
        f1, f2 = feats(r), feats(r2)
        rows.append((f1, f2, r, r2)); keys |= set(f1) | set(f2)
keys = sorted(keys, key=str); idx = {k: i for i, k in enumerate(keys)}
A = np.zeros((len(rows), len(keys))); b = -np.ones(len(rows))
for j, (f1, f2, _, _) in enumerate(rows):
    for k, v in f2.items(): A[j, idx[k]] += v
    for k, v in f1.items(): A[j, idx[k]] -= v
res = linprog(np.zeros(len(keys)), A_ub=A, b_ub=b, bounds=[(-100, 100)] * len(keys), method='highs')
print(res.status, res.message, len(rows), 'constraints', len(keys), 'features')
if res.status == 0:
    for k, v in zip(keys, res.x):
        if abs(v) > 1e-6: print(k, round(v, 3))
