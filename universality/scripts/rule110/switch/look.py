"""Spacetime of one insertion: objects right of the front's raw stream, at
several times after T0.  Prints each non-A object and summarises runs of As.
python3 -I look.py STATE JUNK PT PX T0 X D NG KEY DIST T1,T2,... [W]"""
import os, sys, time
from fractions import Fraction
Q3 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'q3')
sys.path.insert(0, Q3)
import arrive as AR
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import convlib as C
import stphased
if os.environ.get("STPH"): stphased.install(os.environ["STPH"].split(","))
state, junk = int(sys.argv[1]), sys.argv[2]
PT, PX, T0 = map(int, sys.argv[3:6]); X = sys.argv[6]; D, NG = int(sys.argv[7]), int(sys.argv[8])
key = sys.argv[9]; dist = int(sys.argv[10])
TS = [int(a) for a in sys.argv[11].split(',')]
W = int(sys.argv[12]) if len(sys.argv) > 12 else 9000
t0 = time.time()
E = AR.Engine(state, junk, PT, PX, T0, L=max(TS) + D + 1100 * NG + 4000)
if key == 'control':
    y, n1 = E.xv0, E.n
else:
    k0 = eval(key, {'Fraction': Fraction})
    c = next(c for c in AR.candidates(E, X, D, NG) if c[5] == k0 and c[6] == dist)
    y, n1 = AR.splice(E, c)
t = 0
for T in TS:
    y = AR.run_from(y, T - t); t = T
    loc = int(E.lo + PX / PT * T)
    ids = AR.ident(y, n1, E.T0 + T, loc - 3000, loc + W)
    objs = [('S' if C.is_stream(z[0]) else z[0], z[2][0] - loc) for z in ids]
    k = 0
    while k < len(objs) and objs[k][0] == 'S':
        k += 1
    out = []; run = []
    for nm, x in objs[k:]:
        if nm == 'A':
            run.append(x); continue
        if run:
            g = [b - a for a, b in zip(run, run[1:])]
            out.append('A*%d@%d%s' % (len(run), run[0], (' gaps~%s' % sorted(set(g))[:4]) if g else ''))
            run = []
        out.append('%s@%d' % (nm, x))
    if run:
        g = [b - a for a, b in zip(run, run[1:])]
        out.append('A*%d@%d%s' % (len(run), run[0], (' gaps~%s' % sorted(set(g))[:4]) if g else ''))
    print('T', T, '| left stream ends', objs[k-1][1] if k else None, '|', ' '.join(out), flush=True)
print('secs', round(time.time() - t0, 1))
