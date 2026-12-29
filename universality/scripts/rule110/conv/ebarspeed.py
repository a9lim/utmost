"""How fast does a crossed Ebar (or G1) move through a uniform A train?
An exact train of K single A's (class k, fixed-time spacing about S) and
one glider right of its first-arriving A, at time-phase j; the glider's
world line is read off at intervals while A's cross it.

python3 -I ebarspeed.py GLIDER k S [K] [j]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import convlib as C                    # noqa: F401  (sets sys.path)
from srclib import place_right, wvec, Field, st   # noqa: E402

g = sys.argv[1]
k, S = int(sys.argv[2]), int(sys.argv[3])
K = int(sys.argv[4]) if len(sys.argv) > 4 else 40
j = int(sys.argv[5]) if len(sys.argv) > 5 else 0
w = wvec(k, S)
items = [('A', (i * w[0], i * w[1])) for i in range(K)]
t0 = max(v[0] for _, v in items)
vg = place_right('A', items[-1][1], g, j, 20, t0=t0)
items.append((g, vg))
T = int(1.2 * S * K)
f = Field(items, t0, margin=T + 400)
pts = []
step = max(50, T // 40)
for r in range(0, T, step):
    ids = f.identify()
    pos = [(n, ab[0]) for n, v, ab in ids if n != 'A']
    nA_right = sum(1 for n, v, ab in ids if n == 'A' and pos and ab[0] > pos[0][1])
    pts.append((f.t, pos[:3], nA_right))
    f.run(step)
for p in pts[::4]:
    print(p)
# velocity from first and last position of the first non-A object
xs = [(t, pos[0][1]) for t, pos, n in pts if pos]
if len(xs) > 2:
    (ta, xa), (tb, xb) = xs[1], xs[-1]
    print('velocity %.4f over %d steps' % ((xb - xa) / (tb - ta), tb - ta))
