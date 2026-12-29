"""Two-object payloads behind Cook's gun, structured by the single-object
outcome: every single object behind the gun becomes an escort (a locked
Ebar, gun-frame period 2) or vanishes, so a pair is either one object in
the pristine stream (the first vanished) or a second object Y meeting an
already settled escort.  This takes the second case exhaustively in time:
an escort is settled first, then Y is inserted 0-60 cells behind it at a
random time of the escort's two-period cycle (j in 0..153), phase and gap,
and the gun-frame period of [gun - 20, gun + span] is measured after a
further settle.

python3 -I payload2.py esc_jx:esc_gap N seed [Ys] [settle] [K] [span]
  esc: Ebar phase and tight gap behind the core (dlib.build_tight)
"""
import os
import random
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dlib                                   # noqa: E402

YS = ['Ebar', 'E1', 'E2', 'E3', 'F', 'C1', 'C2', 'C3', 'D1', 'D2', 'G1', 'Bbar']


def escort_base(jx, gap, T, pre=4000):
    row, g0, pos = dlib.build_tight([('g', 'gun', 0, 0), ('g', 'Ebar', jx, gap)], T + pre)
    r = dlib.Run(row, g0)
    r.advance(pre)
    p, wins = dlib.gun_period(r, 12, 20, 600)
    return r, p


def escort_end(r, lo=45, hi=900):
    """Cell (relative to the core start) just right of the first non-A
    defect behind the gun at the current time (approximate gun position)."""
    s, off = r.string()
    k, rem = divmod(r.t, 77)
    g = r.g0 - 20 * k + off - (20 * rem) // 77
    for n, v, (a, b) in dlib.ident(s, r.t, g + lo, g + hi):
        if n != 'A':
            return b - g, n
    return None, None


def run(base, j, Y, jy, gap, settle, K, span):
    r = dlib.Run('0', base.g0)
    r.W, r.x, r.t = base.W, base.x, base.t
    r.advance(j)
    e, name = escort_end(r)
    if e is None:
        return 'noescort', None
    r2, dist = dlib.insert(r, 'behind', Y, jy, e + gap - dlib.CORE)
    r2.advance(settle)
    guns = dlib.find_guns(r2, 150, 150)
    p, wins = dlib.gun_period(r2, K, 20, span)
    code = 'dead' if not guns else ('pristine' if guns == [(0, 0)] else 'shifted')
    return code, p


if __name__ == '__main__':
    ejx, egap = (int(z) for z in sys.argv[1].split(':'))
    N, seed = int(sys.argv[2]), int(sys.argv[3])
    ys = sys.argv[4].split(',') if len(sys.argv) > 4 and sys.argv[4] else YS
    settle = int(sys.argv[5]) if len(sys.argv) > 5 else 4000
    K = int(sys.argv[6]) if len(sys.argv) > 6 else 30
    span = int(sys.argv[7]) if len(sys.argv) > 7 else 900
    T = settle + 77 * (K + 4) + 160
    base, p0 = escort_base(ejx, egap, T)
    e0, n0 = escort_end(base)
    print('escort', ejx, egap, 'period', p0, 'ends at', e0, n0, flush=True)
    rng = random.Random(seed)
    for Y in ys:
        hist = Counter()
        for _ in range(N):
            j = rng.randrange(154)
            jy = rng.randrange(dlib.period_of(Y))
            gap = rng.randrange(61)
            code, p = run(base, j, Y, jy, gap, settle, K, span)
            hist[(code, p)] += 1
            if code == 'shifted' or (code == 'pristine' and p not in (1, 2)):
                print('   ', Y, 'j', j, 'jy', jy, 'gap', gap, code, 'period', p, flush=True)
        print('==', Y, dict(hist), flush=True)
