"""Composite movers in the gun frame?  A small payload (two or three
E-family gliders close together) behind Cook's gun; after settling, does
anything keep moving relative to the gun?  Prints, per payload, the
non-A defects' gun-frame positions at two late times and their drift.

python3 -I movers.py T name1,name2[,name3] j-list gap-list
"""
import os
import sys
import itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gunarr


def late(payload, T, t1, t2):
    row, lead = gunarr.build(payload, T)
    W = len(row)
    x = int(row, 2)
    span = sum(it[1] for it in payload) + 60 * len(payload) + 2500
    out = {}
    for t in range(T + 1):
        if t in (t1, t2):
            g = gunarr.gun_pos(t)
            ds = gunarr.snapshot(x, W, lead, int(g) - 60, int(g) + span)
            g0 = round(g)
            out[t] = [a - g0 for a, w in ds if w != 6 and a - g0 > 80]
        x = gunarr.step(x)
    return out[t1], out[t2]


if __name__ == '__main__':
    T = int(sys.argv[1])
    names = sys.argv[2].split(',')
    js = [int(a) for a in sys.argv[3].split(',')]
    gaps = [int(a) for a in sys.argv[4].split(',')]
    t1, t2 = T - 20000, T
    for combo in itertools.product(js, repeat=len(names) - 1):
        for gs in itertools.product(gaps, repeat=len(names) - 1):
            payload = [(0, 250, names[0])] + [(j, g, n) for j, g, n in zip(combo, gs, names[1:])]
            a, b = late(payload, T, t1, t2)
            moving = len(a) != len(b) or any(abs(p - q) > 30 for p, q in zip(a, b))
            print(payload[1:], len(a), a, b, 'MOVING' if moving else '', flush=True)
