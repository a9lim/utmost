"""Walls level with state-aware features; potential on (0,0) only. Negative cycles = obstructions."""
import sys, pickle
import numpy as np
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..'))
from lplevels import Cert
from dfeat import dfeats, nearest_map
from evalcert import *
c = Cert(open(sys.argv[1]).readline()); c.levels = []
nl = nearest_map(c.kl, c.dl, c.n); nr = nearest_map(c.kr, c.dr, c.n)
trans = c.transitions(); n = c.n
FL = dfeats(c.kl, n, c.dl, ['walls'], nl); FR = dfeats(c.kr, n, c.dr, ['walls'], nr)
AL = FL.matrices(); AR = FR.matrices(); aL = {k: v.T for k, v in AL.items()}; aR = AR
IL = {nm: i for i, nm in enumerate(FL.names)}; d = len(FL.names)
def W(cl):
    a, q, s, b = c.decode(cl)
    M = np.zeros((d, d), dtype=object)
    M[0, 0] = (1 if nl[a] == s else 0) + (1 if nr[b] == s else 0)
    for y in range(n): M[IL['pw%d' % y], 0] += 1; M[0, IL['pw%d' % y]] += 1
    return M
delta = {}; offbad = 0
for ti, t in enumerate(trans):
    right, src, dst, near, far = t
    if right:
        b2, x = divmod(far, n); a, w = divmod(near, n)
        X = W(src).dot(aR[(b2, x)]); Y = aL[(a, w)].dot(W(dst))
    else:
        a2, x = divmod(far, n); b, w = divmod(near, n)
        X = aL[(a2, x)].dot(W(src)); Y = W(dst).dot(aR[(b, w)])
    D = X - Y
    if any(D[i, j] < 0 for i in range(d) for j in range(d) if (i, j) != (0, 0)): offbad += 1
    delta[ti] = D[0, 0]
print('off-(0,0) failures', offbad)
cls = sorted({t[1] for t in trans} | {t[2] for t in trans})
phi = {cl: 0 for cl in cls}; pred = {}
for it in range(len(cls) + 1):
    last = None
    for ti, t in enumerate(trans):
        v = phi[t[1]] + delta[ti]
        if v < phi[t[2]]: phi[t[2]] = v; pred[t[2]] = ti; last = t[2]
    if last is None: break
if last is None:
    print('phi feasible; range', min(phi.values()), max(phi.values()))
    strict = sum(1 for ti, t in enumerate(trans) if phi[t[1]] + delta[ti] > phi[t[2]])
    print('strict transitions', strict)
    pickle.dump((phi, delta), open('gwalls2.pkl', 'wb'))
else:
    x = last
    for _ in range(len(cls)): x = trans[pred[x]][1]
    cyc = []; y = x
    while True:
        ti = pred[y]; cyc.append(ti); y = trans[ti][1]
        if y == x: break
    cyc.reverse()
    print('NEGATIVE CYCLE length', len(cyc), 'total', sum(delta[ti] for ti in cyc))
    RL = {}; 
    for ti in cyc[:30]:
        t = trans[ti]; print('  ', 'R' if t[0] else 'L', c.decode(t[1]), '->', c.decode(t[2]), 'delta', delta[ti])
