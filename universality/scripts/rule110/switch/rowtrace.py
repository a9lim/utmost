"""Trace an initial row: front (state 3) + C2 + X at ES window p, phase k.
python3 -I rowtrace.py X p k T1,T2,... [W]"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'q3'))
import arrive as AR
import convlib as C
import stphased
X, p, k = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
TS = [int(a) for a in sys.argv[4].split(',')]
W = int(sys.argv[5]) if len(sys.argv) > 5 else 6000
if os.environ.get('STPH'):
    stphased.install(os.environ['STPH'].split(','))
L = p + 4000 + max(TS) // 3
row0, i = C.make(3, AR.junk_of('C2'), L=L)
assert row0[p:p + 14] == C.ES
row = row0 if X == 'none' else row0[:p] + AR.phased(X, k) + row0[p:]
n = len(row); y = int(row, 2); t = 0
v = -18 / 213
for T in TS:
    y = AR.run_from(y, T - t); t = T
    loc = int(i + v * T)          # E3's predicted place (C2 at i)
    ids = AR.ident(y, n, T, loc - 3000, loc + W)
    objs = [('S' if C.is_stream(z[0]) else z[0], z[2][0] - loc) for z in ids]
    j = 0
    while j < len(objs) and objs[j][0] == 'S':
        j += 1
    out, run = [], []
    def flush():
        if run:
            g = [b - a for a, b in zip(run, run[1:])]
            out.append('A*%d@%d%s' % (len(run), run[0], (' gaps~%s' % sorted(set(g))[:5]) if g else ''))
            run.clear()
    for nm, x in objs[j:]:
        if nm == 'A':
            run.append(x); continue
        flush(); out.append('%s@%d' % (nm, x))
    flush()
    print('T', T, '| raw edge', objs[j - 1][1] if j else None, '|', ' '.join(out), flush=True)
