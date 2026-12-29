"""Cook's gun inside the front's A^5 stream: a short ether lead, so the
front's objects reach the gun from behind (they meet its B's first).  Does
the gun survive, and what comes out on its right?

python3 -I merge2.py T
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

T = int(sys.argv[1]) if len(sys.argv) > 1 else 8000
for lead in (100, 300, 600, 1000):
    row = compose([('g', 'gun', 0, 0), ('wall', 3, int(0.7 * T) + 400)], lead=lead)
    W = len(row)
    g0 = lead + 28
    x = int(row, 2)
    snaps = []
    for t in range(T):
        x = gunarr.step(x)
        if (t + 1) % (T // 4) == 0:
            Wt = max(W, x.bit_length())
            off = Wt - W
            s = format(x, '0%db' % Wt)
            gpos = g0 + off + round(-20 * (t + 1) / 77)
            ids = identify_str(s, t + 1, 0, gpos + 150, min(Wt - 50, gpos + 1500))
            ks = [k for k in a_gaps(ids) if k is not None]
            names = Counter(n for n, v, ab in ids)
            snaps.append('t=%d %s ks=%s' % (t + 1, dict(names), ''.join(map(str, ks[:16]))))
    print('lead', lead)
    for sn in snaps:
        print('   ', sn)
