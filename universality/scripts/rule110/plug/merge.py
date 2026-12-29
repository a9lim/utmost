"""Can a single-A stream be merged into Cook's gun's stream from behind?

The gun walks left at -20/77 emitting a B to the left and an A to the right
each period.  An A stream arriving from the left meets the B's first, and
A + B -> nothing in all 18 classes, so the expectation is that every
incoming A deletes one B and the gun's A stream is untouched.  Here: K
single A's (every phase, gap g) left of the gun, the gun, a wall far right;
after T steps, is the gun alive, and what are the gap classes right of it?

python3 -I merge.py T K
"""
import os
import sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'wall'))
sys.path.insert(0, os.path.join(HERE, '..', 'program'))
sys.path.insert(0, os.path.join(HERE, '..', 'source'))
from lib import compose                      # noqa: E402
import gunarr                                 # noqa: E402
from srclib import identify_str, a_gaps       # noqa: E402

T = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
K = int(sys.argv[2]) if len(sys.argv) > 2 else 20
res = Counter()
for g in (20, 60, 150, 300):
    for ja in range(3):
        for gg in (0, 40, 100):
            lead = T + 400
            items = [('g', 'A', ja, g)] * K + [('g', 'gun', 0, gg), ('wall', 3, int(0.7 * T) + 400)]
            row = compose(items, lead=lead)
            W = len(row)
            # string index of the gun's left edge at t = 0
            g0 = row.find(compose([('g', 'gun', 0, 0)])[20:60])
            x = int(row, 2)
            for t in range(T):
                x = gunarr.step(x)
            Wt = max(W, x.bit_length())
            off = Wt - W
            s = format(x, '0%db' % Wt)
            gpos = g0 + off + round(-20 * T / 77)
            ids = identify_str(s, T, 0, gpos + 150, min(Wt - 50, gpos + 2500))
            ks = [k for k in a_gaps(ids) if k is not None]
            names = Counter(n for n, v, ab in ids)
            pristine = len(ks) > 10 and all(k == 2 for k in ks) and set(names) == {'A'}
            res[(g, pristine)] += 1
            if not pristine:
                print('  g=%d ja=%d gg=%d: %s ks %s' % (g, ja, gg, dict(names), ks[:12]))
for key in sorted(res):
    print('gap %d pristine gun stream %s: %d' % (key[0], key[1], res[key]))
