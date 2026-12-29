"""A C parked next to a lit W wall: does a sparse single-A stream (class k,
spacing S) fire R110D63's event through the receiver chain?  The stream
(K A's) is followed, left to right, by the parked glider (phase jc), then
the wall cut D cells right of it.
python3 -I parkwall.py k S K
"""
import os
import sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'engine'))
from srclib import st, wvec, place_right, Field      # noqa: E402
from d63fast import first_E                            # noqa: E402
import replay                                          # noqa: E402

k, S, K = (int(a) for a in sys.argv[1:4])
w = wvec(k, S)
res = Counter()
ex = {}
for g in ('C1', 'C2', 'C3'):
    for jc in range(7):
        for gc in (30, 60, 100):
            for D in range(0, 120, 8):
                items = replay.build([w], K)
                t0 = max(v[0] for gg, v in items)
                vC = place_right('A', items[-1][1], g, jc, gc, t0=t0)
                items.append((g, vC))
                f = Field(items, t0, margin=3000)
                s = f.string()
                a, b = st.core_at(g, vC, t0)
                p = b - f.x_lo + D
                while s[p] != '1':
                    p += 1
                row = s[:p + 1].lstrip('0')
                T = int(1.5 * (K + 1) * S) + 600
                e = first_E(row, T)
                key = (g, D // 24 * 24)
                ok = e is not None and e > 10
                res[(key, ok)] += 1
                if ok and key not in ex:
                    ex[key] = (jc, gc, D, e)
for g in ('C1', 'C2', 'C3'):
    print(g, ' '.join('D%d-%d:%d/%d' % (d, d + 23, res[((g, d), True)], res[((g, d), True)] + res[((g, d), False)]) for d in range(0, 120, 24)))
print(ex)
