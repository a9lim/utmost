"""A-speed signals at a lit wall: does a group X (A^2, A^3, A^4, ...) riding
in a single-A stream change the W wall so that the stream behind it then
fires R110D63's event?

Row, left to right: ether, K stream A's (period vector of class k,
spacing S), X at `gx` cells after the first-arriving stream A... X is
placed right of the stream; then NA more stream A's right of X (so the
wall is lit before X arrives); then the wall cut D cells on (a cell whose
ether value is 1).  Controls: X = 'A' (one more single A) and no X.

python3 -I wallsig.py k S K [NA]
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

XS = ['A', 'A2s', 'A3s', 'A4s', 'A4', None]


def row_for(period_lr, K, X, jx, gx, NA, D, cutoff):
    items = replay.build(period_lr, K)
    t0 = max(v[0] for g, v in items)
    if X:
        vX = place_right('A', items[-1][1], X, jx, gx, t0=t0)
        items.append((X, vX))
        # NA more stream A's right of X, continuing the stream's period
        last = items[-2][1]
    else:
        last = items[-1][1]
    # NA stream A's right of X (they light the wall before X arrives):
    # the first placed after X, the rest one period apart
    w = period_lr[-1]
    if X:
        v0 = place_right(X, items[-1][1], 'A', 0, max(20, gx), t0=t0)
    else:
        v0 = (last[0] + w[0], last[1] + w[1])
    pre = [('A', (v0[0] + i * w[0], v0[1] + i * w[1])) for i in range(NA)]
    items = items + pre
    t0 = max(v[0] for g, v in items)
    try:
        f = Field(items, t0, margin=3000)
    except ValueError:
        return None
    s = f.string()
    a, b = st.core_at('A', items[-1][1], t0)
    p = b - f.x_lo + D
    while s[p] != '1':
        p += 1
    row = s[:p + 1].lstrip('0')
    return row


if __name__ == '__main__':
    k, S, K = (int(a) for a in sys.argv[1:4])
    NA = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    w = wvec(k, S)
    per = [w]
    res = Counter()
    T = int(1.5 * (K + NA + 2) * S) + 1500
    for X in XS:
        for jx in range(3):
            for gx in (S // 3, S // 2, 2 * S // 3):
                for D in (40, 60, 90):
                    row = row_for(per, K, X, jx, gx, NA, D, None)
                    if row is None:
                        res[(X, 'skip')] += 1
                        continue
                    e = first_E(row, T)
                    res[(X, e is not None and e > 10)] += 1
    for X in XS:
        print(X, 'fires', res[(X, True)], 'quiet', res[(X, False)], 'skipped', res[(X, 'skip')])
