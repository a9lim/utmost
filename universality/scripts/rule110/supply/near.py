"""Near-field seeds behind Cook's gun: random bits written into the cells
just right of the gun's core (where its A's are being made), then the
gun-frame period of the window [gun - 40, gun + span] measured after a
settling time.  Period 1: the seed is gone; 2: escorts; 7 (or a multiple):
the gun died (ether alone repeats every 7 gun periods in this frame); none:
not settled.  Anything else is a gun-frame object of a new period.

python3 -I near.py seed0 nseeds d0 d1 w0 w1 [settle] [K] [span]
  d: gap in cells after the gun's core, w: seed width (both uniform)
"""
import os
import random
import sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'program'))
import gunarr                                   # noqa: E402

CORE = 41


def run(seed, d, w, settle=15400, K=60, span=700, bits=None):
    T = settle + 77 * K
    row, lead = gunarr.build([], T)
    rng = random.Random(seed)
    a = lead + 28 + CORE + d
    if bits is None:
        bits = ''.join(rng.choice('01') for _ in range(w))
    row = row[:a] + bits + row[a + len(bits):]
    W = len(row)
    x = int(row, 2)
    wins = []
    for t in range(T + 1):
        if t >= settle and (t - settle) % 77 == 0:
            Wt = max(W, x.bit_length())
            off = Wt - W
            s = format(x, '0%db' % Wt)
            lo = lead + 28 - 20 * (t // 77) - 40 + off
            wins.append(s[lo:lo + span])
        x = gunarr.step(x)
    for p in range(1, K // 2):
        if all(wins[i] == wins[i + p] for i in range(K + 1 - p)):
            return p, bits
    return None, bits


if __name__ == '__main__':
    s0, n, d0, d1, w0, w1 = (int(z) for z in sys.argv[1:7])
    settle = int(sys.argv[7]) if len(sys.argv) > 7 else 15400
    K = int(sys.argv[8]) if len(sys.argv) > 8 else 60
    span = int(sys.argv[9]) if len(sys.argv) > 9 else 700
    hist = Counter()
    for sd in range(s0, s0 + n):
        r = random.Random(10 ** 6 + sd)
        d = r.randint(d0, d1)
        w = r.randint(w0, w1)
        p, bits = run(sd, d, w, settle, K, span)
        hist[p] += 1
        if p not in (1, 2, 7, 14, 21, 28) :
            print('seed', sd, 'd', d, 'w', w, 'period', p, bits, flush=True)
    print('hist', dict(hist), flush=True)
