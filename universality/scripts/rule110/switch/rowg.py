"""A reflector in the initial row: front (state 3) + C2 + glider X placed in
ether far right at t = 0, at every ES window in [P0, P1) and time phase k.
Reads the first free Ebar right of the converter (its key against E3's
stream) and, for the wanted keys, the converter at the times given.

python3 -I rowg.py X P0 P1 TKEY [WANT=psi:res,res] [TS=t1,t2,...]
"""
import os, sys
from fractions import Fraction
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'q3'))
import arrive as AR
import convlib as C
import stphased
import refl as R

X = sys.argv[1]; P0, P1, TKEY = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
if os.environ.get('STPH'):
    stphased.install(os.environ['STPH'].split(','))
TS = [int(a) for a in os.environ.get('TS', '30000,60000,120000').split(',')]
want = os.environ.get('WANT')
L = P1 + 4000 + max(TS) // 3
E = AR.Engine(3, 'C2', 213, -18, 6000, L=L)      # E3's stream, for keys
row0, i = C.make(3, AR.junk_of('C2'), L=L)
assert row0 == format(E.xv0, '0%db' % E.n)[:0] + row0     # same base row
words = {k: AR.phased(X, k) for k in range(6)}
tally = Counter()
for p in range(P0, P1):
    if row0[p:p + 14] != C.ES:
        continue
    for k, w in words.items():
        row = row0[:p] + w + row0[p:]
        n = len(row); y = int(row, 2)
        # E's coordinates: absolute x = index in the string; inserting w at
        # p shifts nothing left of p, so E3's stream world lines are unchanged
        t = 0; key = None
        while t < TKEY and key is None:
            for _ in range(20):
                y = C.stepw(y)
            t += 20
            if t < 1500:
                continue
            xs = int(E.lo + E.PS[1] / E.PS[0] * (t - E.T0))
            for z in AR.ident(y, n, t, xs + 60, p + 200):
                if z[0] == 'Ebar' and z[1] is not None:
                    kk, _ = E.key('Ebar', z[1], z[2][0], t)
                    key = (kk, t, z[2][0])
                    break
        if key is None:
            tally[None] += 1
            print(X, 'p', p, 'k', k, 'no Ebar by', TKEY, flush=True)
            continue
        kk, tk, xk = key
        res = (kk[1], str(kk[2] % 12))
        tally[res] += 1
        line = '%s p %d k %d | Ebar %s at t %d x %d | psi,mu%%12 %s' % (X, p, k, kk, tk, xk, res)
        if want and res[0] == int(want.split(':')[0]) and res[1] in want.split(':')[1].split(','):
            for T in TS:
                y = AR.run_from(y, T - t); t = T
                loc = int(E.lo + E.PS[1] / E.PS[0] * (T - E.T0))
                Eb = type('Eb', (), {})()
                f, edge, g = R.fate(E, y, n, T)
                line += ' | T%d %s %s %s' % (T, f, edge, g[:4])
        print(line, flush=True)
for kk, nn in sorted(tally.items(), key=str):
    print(kk, nn)
