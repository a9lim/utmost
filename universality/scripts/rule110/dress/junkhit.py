"""Random junk written next to a running gun's core (overwriting w cells
starting d cells from the core block, ahead or behind, at a random time j
of its cycle), then where the gun is: is there a junk hit that leaves Cook's
gun alive but shifted in time or place (a 'phase shifter')?  As corehit.py,
with the search for gun copies widened to +-400 cells.

python3 -I junkhit.py side N seed [w0 w1] [d0 d1] [settle]
"""
import os
import random
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dlib                                   # noqa: E402
import corehit                                # noqa: E402


def run(side, bits, d, j, settle=3000, K=24):
    T = settle + 77 * (K + 2) + 77
    row, g0 = corehit.base(T)
    r = dlib.Run(row, g0)
    r.advance(j)
    s, off = r.string()
    k, rem = divmod(r.t, 77)
    g = r.g0 - 20 * k + off - (20 * rem) // 77
    if side == 'behind':
        a = g + dlib.CORE + d
    else:
        a = g - d - len(bits)
    s = s[:a] + bits + s[a + len(bits):]
    r2 = dlib.Run(s, r.g0 + off)
    r2.t = r.t
    r2.advance(settle)
    guns = dlib.find_guns(r2, 400, 400)
    p, wins = dlib.gun_period(r2, K, 300, 400)
    if not guns:
        code = 'dead'
    elif len(guns) > 1:
        code = 'multi'
    elif guns[0] == (0, 0):
        code = 'pristine'
    else:
        code = 'shifted'
    return code, guns, p


if __name__ == '__main__':
    side, N, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    w0, w1 = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (4, 30)
    d0, d1 = (int(sys.argv[6]), int(sys.argv[7])) if len(sys.argv) > 7 else (0, 20)
    settle = int(sys.argv[8]) if len(sys.argv) > 8 else 3000
    rng = random.Random(seed)
    hist = Counter()
    for i in range(N):
        w = rng.randint(w0, w1)
        bits = ''.join(rng.choice('01') for _ in range(w))
        d = rng.randint(d0, d1)
        j = rng.randrange(77)
        code, guns, p = run(side, bits, d, j, settle)
        hist[(code, p)] += 1
        if code in ('shifted', 'multi'):
            print(side, 'j', j, 'd', d, bits, code, guns[:4], 'period', p, flush=True)
    print('==', side, dict(hist), flush=True)
