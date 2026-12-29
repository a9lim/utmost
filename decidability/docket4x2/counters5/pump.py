#!/usr/bin/env python3
"""Witnesses that a feature space cannot rank real runs: two visits of one run to one class, the
later with every left and right feature at least the earlier's (so no nonnegative level falls
between them), with the transitions between them all still live.

    pump.py PARTIAL [--n N] [--steps K]
"""
import argparse, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
import numpy as np
import lplevels as LPL, realtr as RT, swaplp as SW
from diag15 import starts


def vec(c, F, mats, xs, dside):
    a = 0
    v = np.zeros(len(F.names), dtype=object); v[0] = 1
    for x in reversed(xs):
        v = mats[(a, x)].dot(v)
        a = dside[a * c.n + x]
    return a, v


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('partial'); ap.add_argument('--n', type=int, default=40)
    ap.add_argument('--steps', type=int, default=3000); ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--show', type=int, default=8)
    ap.add_argument('--random', action='store_true')
    a = ap.parse_args()
    c = LPL.Cert(open(a.partial).read().strip('\n').split('\n')[-1])
    trans = c.transitions()
    live = set(t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels))
    FL = LPL.Feats(c.kl, 2, c.dl); FR = LPL.Feats(c.kr, 2, c.dr)
    import runsides as RS, t15lp as T
    SW.lfeats(FL); SW.rfeats2(FR, T.project(c.kr, c.dr, RS.auto('0=3.2,1=0.1')[1]))
    ML = FL.matrices(); MR = FR.matrices()
    rng = random.Random(a.seed)
    shown = 0
    def rnd():
        for _ in range(a.n):
            span = rng.randint(4, 30); cells = [rng.randint(0, 1) for _ in range(span)]; p = rng.randrange(span)
            yield RT.show(rng.randrange(4), list(reversed(cells[:p])), cells[p], cells[p + 1:])
    for s in (rnd() if a.random else starts(rng, a.n)):
        q, l, h, r = RT.parse(s)
        hist = []
        for t, cfg in RT.steps(c, q, l, h, r, a.steps):
            qq, left, head, right = cfg
            if t not in live:
                hist = []
                continue
            al, vl = vec(c, FL, ML, list(left), c.dl)
            ar, vr = vec(c, FR, MR, list(right), c.dr)
            cl = t[1]
            hit = None
            for (cl0, vl0, vr0, cfg0, k0) in hist:
                if cl0 == cl and all(vl[i] >= vl0[i] for i in range(len(vl))) and all(vr[i] >= vr0[i] for i in range(len(vr))):
                    hit = (cfg0, k0, vl0, vr0)
                    break
            if hit:
                cfg0, k0, vl0, vr0 = hit
                print('start %s: class %d at %d and %d' % (s, cl, k0, len(hist)))
                print('   ', RT.show(*cfg0), list(vl0), list(vr0))
                print('   ', RT.show(*cfg), list(vl), list(vr))
                shown += 1
                break
            hist.append((cl, vl, vr, cfg, len(hist)))
        if shown >= a.show:
            break
    print('features', FL.names, FR.names)


if __name__ == '__main__':
    main()
