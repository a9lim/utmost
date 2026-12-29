"""Random bits written next to a Cook gun's core (behind it, as the supply
lane's near.py did, or ahead of it), with the gun then looked for by exact
place and phase: does any junk leave a live gun displaced (a modulated
gun), not just alive or dead?  near.py's window test counted a displaced
live gun as period 1, the same as a gun the seed left untouched.

python3 -I junkgun.py seed0 n side(R|L) d0 d1 w0 w1 [settle]
"""
import os
import random
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cav
from hitgun import locate


TAU0 = 0          # gun's age before the junk is written (154: its streams are established)


def trial(rng, side, d0, d1, w0, w1, settle):
    tau = TAU0 + rng.randrange(77)
    d = rng.randint(d0, d1)
    w = rng.randint(w0, w1)
    bits = ''.join(rng.choice('01') for _ in range(w))
    T = settle + tau + 400
    row, lead = cav.build([('g', 'gun', 0, 0)], T)
    g0 = cav.gun_cores(row, 1)[0]
    r = cav.Run(row)
    r.go(tau)
    s, off = r.string()
    gpos = int(round(g0 - 20 * tau / 77)) + off
    a = gpos + 41 + d if side == 'R' else gpos - d - w
    s = s[:a] + bits + s[a + w:]
    r.x = int(s, 2)
    r.go(settle)
    return locate(r, g0), (tau, d, bits)


def main():
    s0, n = int(sys.argv[1]), int(sys.argv[2])
    side = sys.argv[3]
    d0, d1, w0, w1 = map(int, sys.argv[4:8])
    settle = int(sys.argv[8]) if len(sys.argv) > 8 else 3000
    global TAU0
    TAU0 = int(sys.argv[9]) if len(sys.argv) > 9 else 0
    hist = Counter()
    for sd in range(s0, s0 + n):
        rng = random.Random(7 * 10 ** 6 + sd)
        res, info = trial(rng, side, d0, d1, w0, w1, settle)
        key = 'dead' if res is None else 'same' if res == (0, 0) else 'shift %d,%d' % res
        hist[key] += 1
        if key not in ('dead', 'same'):
            print('seed', sd, key, 'tau %d d %d bits %s' % info, flush=True)
    print('hist', dict(hist), flush=True)


if __name__ == '__main__':
    main()
