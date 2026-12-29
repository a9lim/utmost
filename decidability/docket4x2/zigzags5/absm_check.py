import sys, collections
sys.path.insert(0, __import__('os').path.dirname(__file__))
import lib
from absm import *
N, G = int(sys.argv[1]), int(sys.argv[2])
cnt = collections.Counter()
def cell(I, x):
    W = dict(I); c = 0
    for i in range(1, x):
        if i not in W: c = 1 - c
    return c
for I, H, x in lib.gen(N, G):
    if cell(I, x) != 0: cnt['spurious'] += 1; continue
    s = from_walls(0, H, I, x)
    assert wf(s), (s, I, H, x)
    L2, H2, I2, x2 = to_walls(s)
    assert (I2, H2, x2) == (I, H, x), (s, I, H, x, I2, H2, x2)
    assert phi(s) == M.phi(0, H, I, x), (s, phi(s), M.phi(0, H, I, x))
    assert sigma(s) == M.sigma(I, 0)
    inf = lib.info(I, H, x)
    cy = cycle(s)
    if inf is None:
        cnt['halt' if cy is None else 'BADhalt'] += 1; continue
    if cy is None: cnt['BADhalt2'] += 1; continue
    s2 = cy[-1][1]
    L1, H1, I1, x1 = inf['after']
    t = from_walls(L1, H1, I1, x1) if I1 else None
    if I1:
        ok = (t == s2) or (not s2[1] and not s2[3] and not t[1] and not t[3])
    else:
        ok = not s2[1] and not s2[3]
    cnt['ok' if ok else 'BAD'] += 1
    if not ok and cnt['BAD'] < 4: print('BAD', s, '->', s2, 'walls say', t, inf['after'])
print(cnt)
