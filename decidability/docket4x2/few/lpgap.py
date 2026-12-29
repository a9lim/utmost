"""An additive potential over a visit map in gaps, by LP (few lane, 4x2-few.md).

    lpgap.py MACHINE LEN N RLEN G

MACHINE is 5 or 12 (the pass functions of pass5.py / pass12.py). Visits come from every word of
LEN free cells and N random words of RLEN cells, iterated. Phi = W1(g1) + sum_{i>=2} W(g_i),
weights free below G and a*g + b_{g mod 6} above; nonnegative; Phi falls by 1 a visit."""
import itertools, random, sys
import numpy as np
from scipy.optimize import linprog
mach, L, N, RL, G = sys.argv[1], *map(int, sys.argv[2:6])
if mach == '5':
    from pass5 import onepass, gaps
    def mk(bits): return bits + '1'
    def run(w):
        o, nw, sh, t = onepass(w + '000', 200000); return o, nw
    def gp(w): return gaps(w)
else:
    from pass12 import onepass
    from gaps12 import gaps as g12
    def mk(bits): return '10' + bits + '1'
    def run(w):
        o, nw, sh, t = onepass(w + '000', 200000); return o, nw
    def gp(w): return g12(w)
trans = set()
def chain(w):
    for _ in range(60):
        if mach == '12' and gp(w)[:2] == [1, 2]:
            return  # the glider, in the closed set
        o, nw = run(w)
        if o != 'ret':
            return
        trans.add((tuple(gp(w)), tuple(gp(nw))))
        w = nw.rstrip('0')
for n in range(L + 1):
    for bits in itertools.product('01', repeat=n):
        chain(mk(''.join(bits)))
random.seed(3)
for _ in range(N):
    p = random.choice([0.1, 0.2, 0.35, 0.5, 0.65])
    chain(mk(''.join('1' if random.random() < p else '0' for _ in range(RL))))
print(len(trans), 'visits; largest gap', max(max(a + b) for a, b in trans if a + b))
P = 6
nv = 2 * G + 2 * (P + 1)
def vec(gs):
    v = np.zeros(nv)
    for i, g in enumerate(gs):
        base, lin = (0, 2 * G) if i == 0 else (G, 2 * G + P + 1)
        if g < G: v[base + g] += 1
        else: v[lin] += g; v[lin + 1 + g % P] += 1
    return v
A, B = [], []
for a, c in trans:
    if mach == '5' and c and c[0] % 3 == 1:
        A.append(-vec(a)); B.append(-1)  # c halts next: Phi(c) counts as 0
    else:
        A.append(vec(c) - vec(a)); B.append(-1)
res = linprog(np.ones(nv), A_ub=np.array(A), b_ub=np.array(B), bounds=[(0, None)] * nv, method='highs')
print(res.status, res.message)
if res.status == 0:
    x = [round(float(v), 3) for v in res.x]
    print('W1', x[:G]); print('W ', x[G:2 * G]); print('lin1', x[2 * G:2 * G + P + 1]); print('lin', x[2 * G + P + 1:])
