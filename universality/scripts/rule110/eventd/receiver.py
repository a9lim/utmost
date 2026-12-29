"""Halt receivers: A trains hitting a C parked next to a W wall.

For each parked C (C1, C2, C3, every phase, gap 0..27 to the wall cut) and
each train of k single A's (k = 1..6, every A phase, spacing 0..13), does
R110D63's event fire, and when?  A receiver for a 'dark' layout (nothing
reaches the wall region before the halt) is any (C, train) that fires.

python3 -I receiver.py [kmax]
"""
import sys, os
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'wall'))
sys.path.insert(0, os.path.join(HERE, '..', 'engine'))
from lib import compose, SPEC
from d63fast import first_E

kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
L = ('ether', 0, 300)
CUTS = [3, 7, 9, 11, 13]
# quiet check: parked C alone never fires
quiet_bad = []
for c in ('C1', 'C2', 'C3'):
    for jc in range(7):
        for gc in range(28):
            for cut in CUTS:
                row = compose([L, ('g', c, jc, 0), ('wall', cut, gc)]).lstrip('0')
                if first_E(row, 1500) is not None:
                    quiet_bad.append((c, jc, gc, cut))
print('parked C alone, E fires:', len(quiet_bad), 'of', 3 * 7 * 28 * len(CUTS), quiet_bad[:8])
qb = set(quiet_bad)
fires = defaultdict(Counter)
tot = Counter()
for c in ('C1', 'C2', 'C3'):
    for jc in range(7):
        for gc in range(0, 28, 3):
            for cut in (3, 9):
                if (c, jc, gc, cut) in qb:
                    continue
                for k in range(1, kmax + 1):
                    for ja in range(3):
                        for g in (0, 2, 5, 9, 13):
                            row = compose([L] + [('g', 'A', ja, g)] * k + [('g', c, jc, 0), ('wall', cut, gc)]).lstrip('0')
                            e = first_E(row, 1500)
                            tot[(c, k)] += 1
                            if e is not None:
                                fires[(c, k)][(jc, gc, cut, ja, g)] = e
for key in sorted(tot):
    print(key, 'fires', len(fires[key]), 'of', tot[key], sorted(fires[key].items())[:3])
