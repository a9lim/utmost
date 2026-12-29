"""Which state does a turn of the C2 loop pass through after its sixth A,
D1 or C3?  (A + E1 has three classes: two give D1, one C3; both are then
absorbed by the seventh A, so the pair table can't see the difference, but
the halt channel of haltD.py needs a D1 there.)

One turn with gap classes (g0 .. g6) from the plug outwards, gaps 1, 2 from
a good pair, the rest varied; the plug's states are read off every 3 steps
and the state after the sixth collision reported.

python3 -I turnstate.py [S]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itertools import product
from collections import Counter, defaultdict
import plib
from plib import st, Field, wvec, place_right
from srclib import G_PAIRS


def states(ks, S, T=None):
    vs = [(0, 0)]
    for k in ks:
        w = wvec(k, S)
        t, x = vs[-1]
        vs.append((t - w[0], x - w[1]))
    vs = vs[::-1]
    items = [('A', v) for v in vs]
    vC = place_right('A', vs[-1], 'C2', 0, 30, t0=2)
    items.append(('C2', vC))
    t0 = max(v[0] for g, v in items)
    a, b = st.core_at('C2', vC, t0)
    T = T or int(1.5 * S * (len(ks) + 1)) + 300
    f = Field(items, t0, margin=T + 200)
    seq = []
    prev = None
    lo = max(f.trust + 2, a - 450 - f.x_lo)
    hi = b + 90 - f.x_lo
    for _ in range(0, T, 4):
        ids = f.identify(lo=lo, hi=hi)
        near = tuple(n for n, v, rng in ids
                     if n != 'A' and a - 400 < rng[0] < b + 60 and not n.startswith('?'))
        if near and near != prev:
            seq.append(near)
            prev = near
        f.run(4)
    return seq


if __name__ == '__main__':
    S = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    tab = defaultdict(Counter)
    for g1, g2 in sorted(p for p in G_PAIRS if p[0] != 0):
        for g3, g4 in product(range(6), repeat=2):
            ks = [4, g1, g2, g3, g4, 4, 4]
            seq = states(ks, S)
            names = [s[0] for s in seq if len(s) == 1]
            # the state between the sixth and seventh A
            six = names[6] if len(names) > 6 else '?'
            tab[(g1, g2)][(g3, g4, six)] += 1
    for (g1, g2), c in sorted(tab.items()):
        d1 = sorted((g3, g4) for (g3, g4, s) in c if s == 'D1')
        c3 = sorted((g3, g4) for (g3, g4, s) in c if s == 'C3')
        other = sorted((g3, g4, s) for (g3, g4, s) in c if s not in ('D1', 'C3'))
        print('gaps 1,2 = %s: D1 at %d, C3 at %d, other %d %s'
              % ((g1, g2), len(d1), len(c3), len(other), other[:6]))
        print('    C3 at (g3, g4):', ' '.join('%d%d' % x for x in c3))
