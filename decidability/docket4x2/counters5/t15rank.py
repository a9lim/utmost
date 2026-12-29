#!/usr/bin/env python3
"""The T15 certificate of `decidability/data/4x2-counters4-certs.txt`, from scratch.

    t15rank.py OUT [--window K] [--time S]

1. Side automata (`psides.py`): on the left the run in progress (`runsides` `0=1.2,1=1.2`) times
   the last K cells (default 3); on the right the run in progress (`0=3.2,1=0.1`) times the
   parse of the trail since the last run of two or more 0s (`psides.trail_auto`).
2. `utmost rank --sweep` over their product with the hand closed set `counters4/sets/t15.ctr`
   (one thread, so the levels do not depend on scheduling); its partial certificate keeps the
   levels it found.
3. LP levels over the counter features (`swaplp.py`, `lfeats` and `rfeats2`) until no needed
   transition is left, then the frontier level; the line is checked (`lplevels.check`) and
   appended to OUT.
"""
import argparse, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
import psides as P, runsides as RS
from t15lp import product

SPEC = '0LB---_1RC0LC_0RD0LA_1LA0RC'
U = os.environ.get('UTMOST', os.path.join(HERE, '..', '..', '..', 'target', 'release', 'utmost'))
CLOSED = os.path.join(HERE, '..', 'counters4', 'sets', 't15.ctr')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('out'); ap.add_argument('--window', type=int, default=3)
    ap.add_argument('--time', default='300')
    a = ap.parse_args()
    dl = product(RS.auto('0=1.2,1=1.2')[1], P.window_auto(a.window))
    dr = product(RS.auto('0=3.2,1=0.1')[1], P.trail_auto())
    with tempfile.TemporaryDirectory() as tmp:
        sides = os.path.join(tmp, 'sides.txt'); part = os.path.join(tmp, 'partial.txt')
        open(sides, 'w').write('%d\t%d\t%s\t%s\n' % (len(dl) // 2, len(dr) // 2,
                                                     ','.join(map(str, dl)), ','.join(map(str, dr))))
        env = dict(os.environ, UTMOST_RANK_SIDES=sides, UTMOST_RANK_PARTIAL=part)
        r = subprocess.run([U, 'rank', SPEC, '--sweep', '--threads', '1', '--time-limit', a.time,
                            '--closed', '@' + CLOSED], env=env, capture_output=True, text=True)
        print(r.stdout.strip().split('\n')[-2:], flush=True)
        r = subprocess.run([sys.executable, os.path.join(HERE, 'swaplp.py'), part, '--out', a.out],
                           capture_output=True, text=True)
        print(r.stdout, r.stderr[-2000:])
        sys.exit(r.returncode)


if __name__ == '__main__':
    main()
