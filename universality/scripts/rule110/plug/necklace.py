"""Which periodic single-A streams does a parked C2 plug?  The source lane's
pair table predicts: a word of gap classes (k_0 .. k_{m-1}), repeated, is
absorbed at every alignment iff every cyclically consecutive pair
(k_i, k_{i+1}) is in G_PAIRS, when gcd(m, 7) = 1 (the 7-A turn walks
through every alignment).  When 7 | m the turn's alignment is locked, and
only the pairs at turn positions 1, 2 (mod 7) of the chosen alignment
should matter.

Here every necklace of length <= M is run against a C2 (in ether, the
source lane's probe criterion), with gap spacings either fixed (about S
cells) or random per gap (40 .. 200 cells), and the outcome compared with
the prediction.

python3 -I necklace.py all M S [seed]   # every necklace, length 1..M
python3 -I necklace.py lock N S [seed]  # N random length-7 words, every
                                        # alignment
"""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itertools import product
import plib
from plib import st, Field, wvec, place_right
from srclib import G_PAIRS, good_cyclic


def necklaces(m):
    seen = set()
    out = []
    for w in product(range(6), repeat=m):
        rots = [w[i:] + w[:i] for i in range(m)]
        c = min(rots)
        if c in seen:
            continue
        # primitive only
        if any(w == w[d:] + w[:d] for d in range(1, m) if m % d == 0):
            seen.add(c)
            continue
        seen.add(c)
        out.append(c)
    return out


def build(ks, spac, jc=0):
    """A's with gap classes ks (from the plug outwards; ks[0] between the
    first and second A to arrive), gap i about spac[i] cells; C2 right."""
    vs = [(0, 0)]
    for k, S in zip(ks, spac):
        w = wvec(k, S)
        t, x = vs[-1]
        vs.append((t - w[0], x - w[1]))
    vs = vs[::-1]
    items = [('A', v) for v in vs]
    vC = place_right('A', vs[-1], 'C2', jc, 30, t0=2)
    items.append(('C2', vC))
    return items, vC


def leaks(ks, spac, jc=0, probe_off=30, tail=10):
    """True if anything passes a probe right of the C2 before the A `tail`
    places from the end of the train reaches the C2's position."""
    items, vC = build(ks, spac, jc)
    t0 = max(v[0] for g, v in items)
    a, b = st.core_at('C2', vC, t0)
    _, xa, _ = st.instance_cells('A', items[tail][1], t0, 0, 0)
    T = int(1.5 * (a - xa))
    f = Field(items, t0, margin=T + 200)
    p = b + probe_off - f.x_lo
    hist = []
    for t in range(T):
        hist.append((f.x >> p) & 7)
        if t >= 7 and hist[t] != hist[t - 7]:
            return True, t
        f.x = st.step(f.x, f.mask)
    return False, None


LO, HI = 40, 200


def spacings(n, S, rnd):
    if rnd is None:
        return [S] * n
    return [rnd.randint(LO, HI) for _ in range(n)]


if __name__ == '__main__':
    mode = sys.argv[1]
    if os.environ.get('TIGHT'):
        LO, HI = [int(a) for a in os.environ['TIGHT'].split(',')]
    if mode == 'all':
        M, S = int(sys.argv[2]), sys.argv[3]
        rnd = random.Random(int(sys.argv[4])) if S == 'rand' else None
        S = None if S == 'rand' else int(S)
        agree = disagree = 0
        bad = []
        for m in range(1, M + 1):
            for w in necklaces(m):
                reps = -(-(7 * m + 24) // m)    # every alignment, two extra turns, the tail
                ks = list(w) * reps
                pred = good_cyclic(w)
                for _ in range(20):         # tight spacings can overlap
                    try:
                        lk, t = leaks(ks, spacings(len(ks), S, rnd))
                        break
                    except ValueError:
                        continue
                if pred == (not lk):
                    agree += 1
                else:
                    disagree += 1
                    bad.append((w, pred, lk, t))
            print('length <= %d: agree %d, disagree %d' % (m, agree, disagree))
            sys.stdout.flush()
        for b in bad:
            print('  disagree', b)
    elif mode == 'lock':
        N, S = int(sys.argv[2]), sys.argv[3]
        rnd = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
        rs = rnd if S == 'rand' else None
        S = None if S == 'rand' else int(S)
        agree = disagree = 0
        tested = 0
        while tested < N:
            w = tuple(rnd.randrange(6) for _ in range(7))
            for r in range(7):
                # alignment r: the first A to arrive is at word position r
                ww = w[r:] + w[:r]
                pred = (ww[1], ww[2]) in G_PAIRS
                ks = list(ww) * 6
                lk, t = leaks(ks, spacings(len(ks), S, rs))
                if pred == (not lk):
                    agree += 1
                else:
                    disagree += 1
                    print('  disagree', w, 'r', r, 'pred', pred, 'leak', lk, t)
            tested += 1
        print('locked length-7 words: %d words x 7 alignments: agree %d, disagree %d'
              % (N, agree, disagree))
