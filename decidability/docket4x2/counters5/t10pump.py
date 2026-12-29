#!/usr/bin/env python3
"""T10: two visits of one real run to one class with every feature at least as large (no
nonnegative level can fall between them).

    t10pump.py PARTIAL START [--std TAGS]
"""
import argparse, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'counters3'))
import lplevels as LPL, realtr as RT
import t10lp as TL, t10 as T10
from pump import vec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('partial'); ap.add_argument('start'); ap.add_argument('--std', default='')
    ap.add_argument('--steps', type=int, default=6000)
    a = ap.parse_args()
    c = LPL.Cert(open(a.partial).read().strip('\n').split('\n')[-1])
    trans = c.transitions()
    live = set(t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels))
    FL, FR = TL.feats(c, T10.DL, T10.DR, [x for x in a.std.split(',') if x])
    ML, MR = FL.matrices(), FR.matrices()
    q, l, h, r = RT.parse(a.start)
    hist = []
    k = 0
    for t, cfg in RT.steps(c, q, l, h, r, a.steps):
        k += 1
        if t not in live:
            hist = []
            continue
        qq, left, head, right = cfg
        _, vl = vec(c, FL, ML, list(left), c.dl)
        _, vr = vec(c, FR, MR, list(right), c.dr)
        for (cl0, vl0, vr0, cfg0, k0) in hist:
            if cl0 == t[1] and all(vl[i] >= vl0[i] for i in range(len(vl))) and all(vr[i] >= vr0[i] for i in range(len(vr))):
                print('class %d at steps %d and %d' % (t[1], k0, k))
                print('   ', RT.show(*cfg0), list(vl0), list(vr0))
                print('   ', RT.show(*cfg), list(vl), list(vr))
                print('features', FL.names, FR.names)
                return
        hist.append((t[1], vl, vr, cfg, k))
    print('no witness')


if __name__ == '__main__':
    main()
