"""Look for left mirrors: two parked C's hit from the right by one
left-mover X. Keep the cases where both C's are found again exactly where
they were (same cells, possibly at another phase) and some right-mover
(A or D family) leaves to the right.
Usage: python mirror2.py T"""
import sys
from lib import compose, SPEC, glider_word
from r110 import step, bits
from classify import gliders
T = int(sys.argv[1]) if len(sys.argv) > 1 else 600
Cs = ['C1', 'C2', 'C3']
Xs = ['E1', 'E2', 'E3', 'Ebar', 'F', 'G1', 'B', 'Bbar']
hits = []
for ca in Cs:
    for cb in Cs:
        for jb in range(7):
            for g1 in (0, 14, 28):
                base = [('g', ca, 0, 0), ('g', cb, jb, g1)]
                # reference: the C pair alone, evolved T steps (it is stationary)
                ref = compose(base + [('wall', 13, T + 60)], lead=int(1.4 * T) + 80)
                nr = len(ref); xr = int(ref, 2); mr = (1 << (nr + 4)) - 1
                refs = []
                for t in range(T + 8):
                    xr = step(xr, mr)
                    if t >= T - 8:
                        refs.append(xr)
                for X in Xs:
                    for jx in range(SPEC[X][0]):
                        for g2 in (10, 24):
                            items = base + [('g', X, jx, g2), ('wall', 13, T + 60)]
                            row = compose(items, lead=int(1.4 * T) + 80)
                            n = len(row); x = int(row, 2); m = (1 << (n + 4)) - 1
                            for t in range(T):
                                x = step(x, m)
                            # C pair restored exactly? compare the 120 cells around it
                            # (positions measured from the left end, which both rows share)
                            L0 = int(1.4 * T) + 80
                            a, b = L0 - 20, L0 + 140
                            ok = None
                            wm = (1 << (b - a)) - 1
                            refw = {((xr2 >> (nr - b)) & wm): tau - 7 for tau, xr2 in enumerate(refs)}
                            for sh in range(-28, 29):
                                v = (x >> (n - b + sh)) & wm
                                if v in refw:
                                    ok = (sh, refw[v])
                                    break
                            if not ok:
                                continue
                            out = gliders(x, 30, n - int(0.7 * T) - 60)
                            names = [nm[0] for d, nm, w in out]
                            if any(nm[0] in 'AD' for nm in names):
                                hits.append((ca, cb, jb, g1, X, jx, g2, ok, names))
                                print(hits[-1], flush=True)
print(len(hits), 'hits')
