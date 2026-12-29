"""Two objects reaching Cook's gun's core within one or two gun periods of
each other: X inserted on side1 at time j1, Y on side2 at time j2 (both in
0 .. 153, so either can come first), random phases, distances 0-28 cells
from the core block.  Outcome codes as corehit.py.

python3 -I pairhit.py side1:X1[,X1...] side2:Y1[,Y1...] N [seed] [settle]
  e.g.  pairhit.py ahead:A,D1 behind:B,G1 300
"""
import os
import random
import sys
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dlib                                   # noqa: E402
import corehit                                # noqa: E402


def run(ins, settle=3000, K=24, left=300, right=400):
    """ins: [(time, side, X, jx, d)] in time order."""
    T = settle + 77 * (K + 4) + 160
    row, g0 = corehit.base(T)
    r = dlib.Run(row, g0)
    used = []
    for t, side, X, jx, d in ins:
        r.advance(t - r.t)
        r, dist = dlib.insert(r, side, X, jx, d)
        used.append(dist)
    r.advance(settle)
    guns = dlib.find_guns(r, 150, 150)
    p, wins = dlib.gun_period(r, K, left, right)
    if not guns:
        code = 'dead'
    elif len(guns) > 1:
        code = 'multi'
    elif guns[0] == (0, 0):
        code = 'pristine'
    else:
        code = 'shifted'
    return code, guns, p, used


if __name__ == '__main__':
    s1, x1 = sys.argv[1].split(':')
    s2, x2 = sys.argv[2].split(':')
    X1, X2 = x1.split(','), x2.split(',')
    N = int(sys.argv[3])
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    settle = int(sys.argv[5]) if len(sys.argv) > 5 else 3000
    if any(X.startswith('Bw') for X in X1 + X2):
        corehit.register_bfam()
    rng = random.Random(seed)
    for a in X1:
        for b in X2:
            hist = Counter()
            notable = defaultdict(list)
            for _ in range(N):
                ins = [(rng.randrange(154), s1, a, rng.randrange(dlib.period_of(a)), rng.randrange(29)),
                       (rng.randrange(154), s2, b, rng.randrange(dlib.period_of(b)), rng.randrange(29))]
                ins.sort()
                code, guns, p, used = run(ins, settle)
                hist[(code, p)] += 1
                if code in ('shifted', 'multi') or (code == 'pristine' and p not in (1, 2, None)):
                    notable[(code, tuple(guns), p)].append(ins)
            print('==', s1, a, '+', s2, b, dict(hist), flush=True)
            for k, v in notable.items():
                print('   ', k, v[:4], flush=True)
