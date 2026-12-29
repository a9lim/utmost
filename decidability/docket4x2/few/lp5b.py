"""#5: the LP of lp5.py over exhaustive words of LEN cells plus N random words of RLEN cells,
weights free up to gap G, then linear (a*g + b_{g mod 3}). lp5b.py LEN N RLEN G. Few lane."""
import itertools, random, sys
import numpy as np
from scipy.optimize import linprog
from pass5 import onepass, gaps
L, N, RL, G = map(int, sys.argv[1:5])
trans = set()
def add_chain(r):
    while True:
        o, nr, sh, t = onepass(r + '000', 200000)
        if o != 'ret':
            return
        trans.add((tuple(gaps(r)), tuple(gaps(nr))))
        r = nr
for n in range(L + 1):
    for bits in itertools.product('01', repeat=n):
        r = ''.join(bits)
        if not r or r[-1] == '1':
            add_chain(r)
random.seed(3)
for _ in range(N):
    p = random.choice([0.1, 0.2, 0.35, 0.5, 0.65])
    add_chain(''.join('1' if random.random() < p else '0' for _ in range(RL)) + '1')
print(len(trans), 'visits; largest gap', max(max(a + b) for a, b in trans if a + b))
# variables: W1[0..G-1], W[0..G-1], a1, b1[0..2], a, b[0..2]  (g >= G: a*g + b[g%3])
nv = 2 * G + 8
def vec(gs):
    v = np.zeros(nv)
    for i, g in enumerate(gs):
        base, lin = (0, 2 * G) if i == 0 else (G, 2 * G + 4)
        if g < G:
            v[base + g] += 1
        else:
            v[lin] += g; v[lin + 1 + g % 3] += 1
    return v
A = [vec(c) - vec(a) for a, c in trans]
res = linprog(np.ones(nv), A_ub=np.array(A), b_ub=-np.ones(len(A)), bounds=[(0, None)] * nv, method='highs')
print(res.status, res.message)
if res.status == 0:
    x = [round(v, 3) for v in res.x]
    print('W1', x[:G]); print('W ', x[G:2 * G]); print('lin1', x[2 * G:2 * G + 4], 'lin', x[2 * G + 4:])
