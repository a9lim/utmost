"""Which of the six uniform single-A train classes does a parked C2 plug?

Train: K A's, translation w (class k = (phi(w) - 10)/14, fixed-time spacing
about S), then a C2 at time-phase jc about `gap` cells right of the last A.
Probe: three cells 100 cells right of the C2; 'dark' = never disturbed.

python3 -I plugclass.py [K] [S ...]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import defaultdict
import srclib
from srclib import st
from srclib import train, wvec, kclass, place_right, Field, probe_run

K = int(sys.argv[1]) if len(sys.argv) > 1 else 40
SS = [int(a) for a in sys.argv[2:]] or [60, 90, 130, 160, 210]
res = defaultdict(list)
for k in range(6):
    for S in SS:
        w = wvec(k, S)
        assert kclass(w) == k
        for jc in range(7):
            items = train(w, K)
            vC = place_right('A', items[-1][1], 'C2', jc, 30)
            items = items + [('C2', vC)]
            T = int(1.5 * K * S) + 1500
            f = Field(items, max(v[0] for g, v in items), margin=T + 200)
            a, b = st.core_at('C2', vC, f.t)
            devs, last, first = probe_run(f, b + 100, T)
            # the train's end can release the loop's D1 (or another
            # product) to the right: count only disturbances before the
            # last A could have reached the C2's start position
            res[(k, S)].append(0 if first is None or first > 1.5 * (K - 1) * S else 1)
for k in range(6):
    line = []
    for S in SS:
        v = res[(k, S)]
        line.append('S%d %s' % (S, ''.join('.' if d == 0 else '#' for d in v)))
        w = wvec(k, S)
    print('k=%d' % k, ' '.join(line))
