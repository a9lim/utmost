"""Single objects that reach Cook's gun's core: X inserted tight against the
core of a running gun at each time j = 0 .. 76 of the gun's cycle, every
phase of X, a few distances (ether cells between the core block and X's
core, raised to match phases), ahead (left) or behind (right).  After `settle` steps: copies of the gun near where an
undisturbed gun would be (time shift s mod 77, cell offset), and the
gun-frame period of the window [gun - left, gun + right].

Outcome codes:
  pristine  the gun at (0, 0) only            (X gone, missed, or absorbed)
  shifted   one gun, at (s, dx) != (0, 0)     (X hit the core and the gun
                                               survived displaced)
  multi     more than one gun
  dead      no gun

python3 -I corehit.py side X[,X...] d[,d...] [settle] [K] [left] [right] [N]
  side: ahead | behind;  N > 0: N random (j, jx, d) triples per glider
  instead of all of them
"""
import os
import sys
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dlib                                   # noqa: E402
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'swap'))


def register_bfam():
    """Register the B-family objects a Bbar becomes as it eats A's
    (A + Bbar -> B~w10, A + B~w10 -> B~w2, A + B~w2 -> B) under the names
    Bw10, Bw2."""
    import catalog
    for a, b, new in (('A', 'Bbar', 'Bw10'), ('A', 'Bw10', 'Bw2')):
        seen = catalog.classes(a, b)
        (n, v), = list(seen.values())[0][2]
        g = dlib.LIB[n]
        dlib.LIB[new] = g
        g.name = new


BASE = {}


def base(T):
    if T not in BASE:
        row, g0, pos = dlib.build_tight([('g', 'gun', 0, 0)], T)
        BASE[T] = (row, g0)
    return BASE[T]


def run(side, X, jx, d, j, settle=3000, K=24, left=300, right=400):
    T = settle + 77 * (K + 2) + 77
    row, g0 = base(T)
    r0 = dlib.Run(row, g0)
    r0.advance(j)
    r, dist = dlib.insert(r0, side, X, jx, d)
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
    return code, guns, p, dist


if __name__ == '__main__':
    side = sys.argv[1]
    Xs = sys.argv[2].split(',')
    if any(X.startswith('Bw') for X in Xs):
        register_bfam()
    if 'Bhat' in Xs or 'H' in Xs:
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'literature'))
        import hreg                           # noqa: F401
    ds = [int(z) for z in sys.argv[3].split(',')]
    settle = int(sys.argv[4]) if len(sys.argv) > 4 else 3000
    K = int(sys.argv[5]) if len(sys.argv) > 5 else 24
    left = int(sys.argv[6]) if len(sys.argv) > 6 else 300
    right = int(sys.argv[7]) if len(sys.argv) > 7 else 400
    N = int(sys.argv[8]) if len(sys.argv) > 8 else 0
    import random
    rng = random.Random(1)
    for X in Xs:
        px = dlib.period_of(X)
        hist = Counter()
        seen = defaultdict(list)
        trip = [(j, jx, d) for j in range(77) for jx in range(px) for d in ds]
        if N and N < len(trip):
            trip = rng.sample(trip, N)
        done = set()
        for j, jx, d in trip:
            code, guns, p, dist = run(side, X, jx, d, j, settle, K, left, right)
            if (j, jx, dist) in done:
                continue
            done.add((j, jx, dist))
            hist[(code, p)] += 1
            key = (code, tuple(guns), p)
            seen[key].append((j, jx, dist))
        print('==', side, X, dict(hist), flush=True)
        for key, lst in sorted(seen.items(), key=lambda kv: str(kv[0])):
            code, guns, p = key
            if code != 'dead' and not (code == 'pristine' and p in (1, 2)):
                print('   ', code, list(guns), 'period', p, 'at (j, jx, dist)', lst[:12],
                      '...' if len(lst) > 12 else '', flush=True)
