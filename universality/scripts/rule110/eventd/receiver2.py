"""Longer A trains on one parked C next to W: A + C1 -> F, A + F -> Ebar,
A + Ebar -> E2, A + E2 -> E1, A + E1 -> D1 is a chain that ends in a D
moving right.  Does a train of k equally spaced A's (k = 1..8, spacing
0..40) on a parked C fire R110D63's event?

python3 -I receiver2.py
"""
import sys, os
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'wall'))
sys.path.insert(0, os.path.join(HERE, '..', 'engine'))
from lib import compose
from d63fast import first_E

L = ('ether', 0, 400)
fires = defaultdict(dict); tot = Counter()
for c in ('C1', 'C2', 'C3'):
    for k in range(1, 9):
        for g in range(0, 41):
            for ja in range(3):
                for jc in range(7):
                    for gc in (0, 6, 12):
                        row = compose([L] + [('g', 'A', ja, g)] * k + [('g', c, jc, 0), ('wall', 3, gc)]).lstrip('0')
                        e = first_E(row, 2500)
                        tot[(c, k)] += 1
                        if e is not None:
                            fires[(c, k)][(g, ja, jc, gc)] = e
for key in sorted(tot):
    f = fires[key]
    gs = Counter(g for (g, ja, jc, gc) in f)
    print(key, 'fires', len(f), 'of', tot[key], 'spacings:', dict(sorted(gs.items())))
import pickle
pickle.dump(dict(fires), open(os.path.join(HERE, 'out_receiver2.pkl'), 'wb'))
