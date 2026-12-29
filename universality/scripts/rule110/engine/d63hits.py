"""R110D63 against what reaches a W wall, with d63's simulator: D1 and D2
at every phase, ether gap and wall cut; A trains of 1..8 at every phase and
spacings 0..13; and an A train followed by a D.  For each row: the TM's
outcome over the run, whether (*) agrees, and for D's the halting round
minus the round at which the wall's 6-suffix first leaves W's period."""
import sys, os
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'wall'))
from lib import compose, SPEC
from d63 import run, star
def dev6(row, R):
    x = int(row, 2); ws = []
    for _ in range(R + 1):
        ws.append(x & 63); x = (x ^ (x << 1)) | (x & ~(x >> 1))
    return next((t for t in range(10, R + 1) if ws[t] != ws[t - 7]), None)
CUTS = [3, 6, 7, 9, 10, 11, 12, 13]
# D hits
res = Counter(); lag = Counter(); agree = 0; n = 0
for nm in ('D1', 'D2'):
    for j in range(SPEC[nm][0]):
        for gap in range(14):
            for cut in CUTS:
                try:
                    row = compose([('ether', 0, 70), ('g', nm, j, 0), ('wall', cut, 10 + gap)]).lstrip('0')
                except Exception:
                    continue
                t6 = dev6(row, 600)
                out, r, _ = run(row, 600)
                s = star(row, 599)
                n += 1; res[out] += 1; agree += (out == 'halt' and s == r)
                if out == 'halt' and t6: lag[r - t6] += 1
print('D hits:', n, dict(res), '(*) agrees', agree, '| halt round - 6-suffix deviation:', dict(sorted(lag.items())))
# A trains
res = Counter(); bad = []; n = 0
for k in range(1, 9):
    for j in range(SPEC['A'][0]):
        for g in range(14):
            for cut in (3, 9, 12):
                try:
                    row = compose([('ether', 0, 70)] + [('g', 'A', j, g)] * k + [('wall', cut, 20)]).lstrip('0')
                except Exception:
                    continue
                R = 400 + 30 * k
                out, r, _ = run(row, R)
                n += 1; res[out] += 1
                if out != 'done': bad.append((k, j, g, cut, out, r))
print('A trains:', n, dict(res), bad[:8])
# A train then a D (the D first in the row, the A's between it and the wall;
# ('ether', ...) restarts the row in lib.compose, so gaps go on the glider items)
res = Counter(); n = 0; miss = []
for k in range(1, 5):
    for g in (0, 5, 10):
        for nm in ('D1', 'D2'):
            for gd in range(0, 28, 3):
                try:
                    row = compose([('ether', 0, 70), ('g', nm, 0, 0), ('g', 'A', 0, gd)] + [('g', 'A', 0, g)] * (k - 1) + [('wall', 3, 20)]).lstrip('0')
                except Exception:
                    continue
                out, r, _ = run(row, 900)
                n += 1; res[out] += 1
                if out != 'halt': miss.append((k, g, nm, gd, out))
print('A train then D:', n, dict(res), miss[:8])
