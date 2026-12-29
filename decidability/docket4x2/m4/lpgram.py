"""LP probe: a weighted window count Psi(x) = sum over cells i of the support of psi(x[i:i+K]) (x padded
with blanks), psi >= 1, and state weights s_r, with s_r + Psi(out) <= Psi(v) for every returning A
visit on words to N cells. Feasible means such a Psi bounds every tape a visit reaches by Psi of its
start. usage: lpgram.py K N [all|no000]"""
import sys, itertools
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, '.')
from rank import A
K, N = int(sys.argv[1]), int(sys.argv[2]); lang = sys.argv[3] if len(sys.argv) > 3 else 'all'
idx = {}
def gram_counts(x):
    c = {}
    xp = x + '0' * K
    for i in range(len(x)):
        g = xp[i:i + K]
        c[g] = c.get(g, 0) + 1
    return c
grams = [''.join(t) for t in itertools.product('01', repeat=K)]
gi = {g: i for i, g in enumerate(grams)}
nv = len(grams) + 3  # psi, s_B, s_C, s_D
rows = []; words = []
for n in range(1, N + 1):
    for t in itertools.product('01', repeat=n - 1):
        w = ''.join(t) + '1'
        if lang == 'no000' and '000' in w: continue
        r = A(w)
        if isinstance(r, str): continue
        s, u = r
        row = np.zeros(nv)
        for g, c in gram_counts(u).items(): row[gi[g]] += c
        for g, c in gram_counts(w).items(): row[gi[g]] -= c
        row[len(grams) + 'BCD'.index(s)] += 1
        rows.append(row); words.append((w, r))
Aub = np.array(rows); bub = np.zeros(len(rows))
bounds = [(1, None)] * len(grams) + [(None, None)] * 3
res = linprog(np.ones(nv) * 0 + np.r_[np.ones(len(grams)), np.zeros(3)], A_ub=Aub, b_ub=bub, bounds=bounds, method='highs')
print('K', K, 'N', N, lang, 'constraints', len(rows), res.status, res.message[:60])
if res.status == 0:
    x = res.x
    for g in grams:
        if abs(x[gi[g]] - 1) > 1e-9: print('  ', g, round(x[gi[g]], 4))
    print('   s_B s_C s_D', [round(v, 4) for v in x[len(grams):]])
