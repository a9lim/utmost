"""M5: an LP for a linear measure on D's call edges (parent word -> child word), features the
length and the counts of the k-grams of the word padded with K-1 blanks.
usage: m5lp.py N K [no00]"""
import sys, itertools, numpy as np
from scipy.optimize import linprog
sys.setrecursionlimit(100000)
from m5v import strip, hd, F
N, K = int(sys.argv[1]), int(sys.argv[2]); lang = sys.argv[3] if len(sys.argv) > 3 else 'all'
memo = {}; E = set()
def D(w):
    w = strip(w)
    if w in memo: return memo[w]
    a, w1 = hd(w)
    def call(x):
        x = strip(x); E.add((w, x)); return D(x)
    if a == 0:
        b, w2 = hd(w1)
        if not w1 or b == 0: res = ('H', None)
        else:
            c, w3 = hd(w2)
            if c == 0: res = ('C', strip((1, 1, 1) + w3))
            else:
                r, u = call(w3); res = (r, None) if r == 'H' else (F[r], strip((1, 1, 1) + u))
    else:
        b, w2 = hd(w1)
        if b == 0: res = ('B', strip((0, 1) + w2))
        else:
            r, u = call(w2)
            if r == 'H': res = ('H', None)
            elif r == 'B': res = ('B', strip((0, 1) + u))
            else:
                r2, u2 = call((1,) + u); res = (r2, None) if r2 == 'H' else (F[r2], strip((1,) + u2))
    memo[w] = res; return res
for n in range(N + 1):
    for w in itertools.product((0, 1), repeat=n):
        if n and w[-1] == 0: continue
        if lang == 'no00' and '00' in ''.join(map(str, w)): continue
        D(w)
pats = list(itertools.product((0, 1), repeat=K))
def feats(w):
    u = list(w) + [0] * (K - 1)
    c = dict.fromkeys(pats, 0)
    for i in range(len(u) - K + 1): c[tuple(u[i:i + K])] += 1
    return [len(w)] + [c[p] for p in pats]
rows = list({tuple(b - a for a, b in zip(feats(p), feats(c))) for p, c in E})
print(len(E), 'edges', len(rows), 'deltas')
nf = len(rows[0]); A = np.array(rows, dtype=float)
res = linprog(c=np.ones(2 * nf), A_ub=np.hstack([A, -A]), b_ub=-np.ones(len(rows)), bounds=[(0, None)] * (2 * nf), method='highs')
print(res.status, res.message)
if res.status == 0:
    a = res.x[:nf] - res.x[nf:]
    for nm, x in zip(['len'] + [''.join(map(str, p)) for p in pats], a):
        if abs(x) > 1e-9: print(' ', nm, round(x, 4))
