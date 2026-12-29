"""The G^n scaffold: Cook's gun with a G1 ahead of it (which swallows every
B, wall lane section 8) and a second glider Y further ahead, which the
receding, growing G^n catches.  Whatever the meeting sends back has to get
through the B's still in flight between the gun and the G^n.

Per run: the gun's copies (find_guns), the gun-frame period of the window
right of the core [gun - 10, gun + right] (the A stream; 1 = pristine), and
the identified objects ahead at the end (to see what the meeting made).

python3 -I scaffold.py N seed [T] [Ys]
"""
import os
import random
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dlib                                   # noqa: E402

YS = ['E1', 'E2', 'E3', 'Ebar', 'F', 'C1', 'C2', 'C3', 'D1', 'D2', 'A', 'G1', 'Bbar']


def run(Y, jy, jg, g2, g1, T, K=30, right=400):
    items = [('g', Y, jy, 0), ('g', 'G1', jg, g2), ('g', 'gun', 0, g1)]
    Tt = T + 77 * (K + 2)
    # lead 1.6 Tt: the left front's A stream (2/3) never reaches the G^n
    row, g0, pos = dlib.build(items, Tt, lead=int(1.6 * Tt) + 400)
    r = dlib.Run(row, g0)
    r.advance(T)
    guns = dlib.find_guns(r, 150, 150)
    p, wins = dlib.gun_period(r, K, 10, right)
    s, g = r.gpos()
    far = [n for n, v, (a, b) in dlib.ident(s, r.t, max(0, g - 4000), g - 30)]
    return guns, p, far


if __name__ == '__main__':
    N, seed = int(sys.argv[1]), int(sys.argv[2])
    T = int(sys.argv[3]) if len(sys.argv) > 3 else 9000
    ys = sys.argv[4].split(',') if len(sys.argv) > 4 else YS
    rng = random.Random(seed)
    hist = Counter()
    for i in range(N):
        Y = rng.choice(ys)
        jy = rng.randrange(dlib.period_of(Y))
        jg = rng.randrange(42)
        g2 = rng.randrange(0, 300)
        g1 = rng.randrange(0, 60)
        guns, p, far = run(Y, jy, jg, g2, g1, T)
        code = 'dead' if not guns else ('pristine' if guns == [(0, 0)] else 'other')
        hist[(Y, code, p)] += 1
        Gs = [n for n in far if n.startswith('G') or '?w' in n]
        print(Y, jy, jg, g2, g1, code, guns[:3], 'right-period', p,
              'ahead:', ' '.join(far[-12:]), flush=True)
    for k in sorted(hist, key=str):
        print('==', k, hist[k])
