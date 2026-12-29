#!/usr/bin/env python3
"""T10: structured starts whose own real transitions do not rank over the features.

    t10single.py PARTIAL [--n N]
"""
import argparse, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'counters3'))
import lplevels as LPL, lpneed as LN, realtr as RT
import t10lp as TL, t10 as T10
from culprits import runs, ranks
from t10real import start


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('partial'); ap.add_argument('--n', type=int, default=60)
    ap.add_argument('--std', default='')
    a = ap.parse_args()
    c = LPL.Cert(open(a.partial).read().strip('\n').split('\n')[-1])
    trans = c.transitions()
    live = set(t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels))
    need = set(t for t in trans if not LN.sweep_ok(c, t))
    FL, FR = TL.feats(c, T10.DL, T10.DR, [x for x in a.std.split(',') if x])
    rng = random.Random(1)
    bad = 0
    for i in range(a.n):
        s = start(rng)
        ts = runs(c, live, [s], 6000)[0]
        if not ranks(c, ts, need, FL, FR):
            bad += 1
            print('alone fails:', RT.show(*s), len(ts), flush=True)
    print('%d of %d fail alone' % (bad, a.n))


if __name__ == '__main__':
    main()
