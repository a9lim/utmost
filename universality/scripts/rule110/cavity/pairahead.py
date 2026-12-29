"""Two gliders ahead of (left of) a Cook gun, the second at gap d from the
gun, the first at gap s from the second; each alone kills the gun (F, Ebar,
D1: hitgun.py).  Does the pair ever leave a live gun, and if so displaced?
This is what two B-stream crossers arriving together from a cavity would
do to gun 2.

python3 -I pairahead.py X1 X2 s_list d_list [settle]   (lists comma-separated)
"""
import os
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cav
from hitgun import locate
from lib import SPEC


def trial(X1, j1, X2, j2, s, d, settle):
    T = settle + 400
    row, lead = cav.build([('g', X1, j1, 0), ('g', X2, j2, s), ('g', 'gun', 0, d)], T)
    g0 = cav.gun_cores(row, 1)[0]
    r = cav.Run(row)
    r.go(settle)
    return locate(r, g0)


def main():
    X1, X2 = sys.argv[1], sys.argv[2]
    ss = [int(v) for v in sys.argv[3].split(',')]
    ds = [int(v) for v in sys.argv[4].split(',')]
    settle = int(sys.argv[5]) if len(sys.argv) > 5 else 3000
    hist = Counter()
    for j1 in range(SPEC[X1][0]):
        for j2 in range(SPEC[X2][0]):
            for s in ss:
                for d in ds:
                    res = trial(X1, j1, X2, j2, s, d, settle)
                    key = 'dead' if res is None else 'same' if res == (0, 0) else 'shift %d,%d' % res
                    hist[key] += 1
                    if key != 'dead':
                        print(X1, j1, X2, j2, s, d, key, flush=True)
    print('hist', dict(hist), flush=True)


if __name__ == '__main__':
    main()
