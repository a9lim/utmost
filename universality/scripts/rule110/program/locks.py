"""Lock points of one Ebar riding on Cook's gun: for each starting gap and
phase, the distance from the gun after T steps (mean, min, max over the
last snapshots) or 'lost'.

python3 -I locks.py T gap0 gap1 gapstep j0,j1,...
"""
import os
import sys
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gunarr


def track(payload, T, every=1000, keep=6):
    row, lead = gunarr.build(payload, T)
    W = len(row)
    x = int(row, 2)
    span = sum(it[1] for it in payload) + 60 * len(payload) + 600
    snaps = []
    for t in range(T + 1):
        if t % every == 0 and t >= T - keep * every:
            g = gunarr.gun_pos(t)
            ds = gunarr.snapshot(x, W, lead, int(g) - 60, int(g) + span)
            g0 = round(g)
            snaps.append([(a - g0, w) for a, w in ds if w != 6 and a - g0 > 80])
        x = gunarr.step(x)
    return snaps


if __name__ == '__main__':
    T, g0, g1, gs = (int(a) for a in sys.argv[1:5])
    js = [int(a) for a in sys.argv[5].split(',')]
    for j in js:
        for gap in range(g0, g1, gs):
            snaps = track([(j, gap)], T)
            ds = [s[0][0] if len(s) == 1 else None for s in snaps]
            if None in ds:
                print(j, gap, 'lost', [len(s) for s in snaps], flush=True)
            else:
                print(j, gap, 'at %.0f [%d..%d]' % (sum(ds) / len(ds), min(ds), max(ds)), flush=True)
