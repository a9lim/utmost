"""Halt = one D inserted into a plugged single-A stream.

Left to right: ether, K single A's of class k (spacing S), a C2 (the old
plug, already running), a W wall.  The halt drops a D1 or D2 into gap n
(between A_n and A_{n+1}, A_0 the first A to reach the plug).  The next A
catches it (A + D1 -> C2, A + D2 -> D1 then C2): a new plug forms there,
and the old plug starves after the A's that were already past, in one of
the seven states of its turn.  A D1 left over runs to the wall in the dark;
an E1/E2 left over runs into the new plug from the dark side, which is the
C1 + E -> C2 D2 (A) source of the item-1 question.

Reports fire / runs per n (so per state of the old plug at starvation),
over D phases and positions inside the gap.

python3 -I haltD.py k S D [nmax]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter, defaultdict
import plib
from plib import st, place_right, uniform_stream, finite_row, Run, wvec


def word_vecs(word, S, start, count):
    """Gap vectors of the periodic class word, from position start."""
    return [wvec(word[(start + i) % len(word)], S) for i in range(count)]


def run_word(word, S, D, n, jd, K, wall_gap=60):
    """As run_one, for a periodic word of gap classes listed from the plug
    outwards (gap i between A_i and A_{i+1})."""
    down_v = word_vecs(word, S, 0, n)
    vs = [(0, 0)]
    for w in down_v:
        vs.append((vs[-1][0] - w[0], vs[-1][1] - w[1]))
    vAn = vs[-1]
    w = wvec(word[n % len(word)], S)
    vA1 = (vAn[0] - w[0], vAn[1] - w[1])
    up_v = word_vecs(word, S, n + 1, K - n - 2)
    us = [vA1]
    for w in up_v:
        us.append((us[-1][0] - w[0], us[-1][1] - w[1]))
    up = [('A', v) for v in us[::-1]]
    t0 = 12
    vD = place_right('A', vA1, D, jd, int(0.4 * S), t0=t0)
    vR = place_right(D, vD, 'A', 0, int(0.3 * S), t0=t0)
    sh = (vR[0] - vAn[0], vR[1] - vAn[1])
    down = [('A', (v[0] + sh[0], v[1] + sh[1])) for v in vs[::-1]]
    vC = place_right('A', down[-1][1], 'C2', 0, 30, t0=t0)
    seq = up + [(D, vD)] + down + [('C2', vC)]
    t0 = max(t0, max(v[0] for g, v in seq))
    row, xc = finite_row(seq, t0, lead=300, wall_gap=wall_gap)
    r = Run(row, xc, t0)
    T = int(1.5 * (K - 3) * S)
    while r.t - t0 < T and r.fire is None:
        r.step(50)
    return r.fire - t0 if r.fire is not None else -1


def run_one(k, S, D, n, jd, frac, K, wall_gap=60, Tmax=None, ja=0):
    """Upstream train (K - n - 1 A's, ending with A_{n+1}), the D about
    frac of the way across the gap, then A_n .. A_0 (a uniform train of
    n + 1 A's whose first one is placed right of the D with consistent
    ether: the D's width shifts the downstream train), the old C2 plug,
    the wall."""
    w = wvec(k, S)
    up = uniform_stream(k, S, K - n - 1)
    vL = up[-1][1]
    t0 = max(jd, ja, 2)
    _, aL, bL = st.instance_cells('A', vL, t0, 0, 0)
    gD = max(int(frac * S), 16)
    vD = place_right('A', vL, D, jd, gD, t0=t0)
    _, aD, bD = st.instance_cells(D, vD, t0, 0, 0)
    gA = max(S - (bD - bL), 16)
    vR = place_right(D, vD, 'A', ja, gA, t0=t0)
    down = [('A', (vR[0] + i * w[0], vR[1] + i * w[1])) for i in range(n + 1)]
    vC = place_right('A', down[-1][1], 'C2', 0, 30, t0=t0)
    seq = up + [(D, vD)] + down + [('C2', vC)]
    t0 = max(t0, max(v[0] for g, v in seq))
    row, xc = finite_row(seq, t0, lead=300, wall_gap=wall_gap)
    r = Run(row, xc, t0)
    T = Tmax or int(1.5 * (K - 3) * S)
    step = 50
    while r.t - t0 < T and r.fire is None:
        r.step(step)
    return r.fire - t0 if r.fire is not None else -1


if __name__ == '__main__' and sys.argv[1] == 'word':
    # python3 -I haltD.py word 15 S D nmax
    word = [int(c) for c in sys.argv[2]]
    S, D = int(sys.argv[3]), sys.argv[4]
    nmax = int(sys.argv[5]) if len(sys.argv) > 5 else 21
    for n in range(nmax):
        fires = runs = 0
        for jd in range(0, 10, 2):
            try:
                f = run_word(word, S, D, n, jd, nmax + 60)
            except ValueError:
                continue
            runs += 1
            fires += f >= 0
        print('word %s S=%d %s n=%2d (n mod 7 = %d): fire %d of %d'
              % (sys.argv[2], S, D, n, n % 7, fires, runs))
        sys.stdout.flush()
elif __name__ == '__main__':
    k, S, D = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    nmax = int(sys.argv[4]) if len(sys.argv) > 4 else 14
    K = nmax + 60
    res = defaultdict(Counter)
    for n in range(nmax):
        for jd in range(0, 10, 2):
            for frac, ja in ((0.25, 0), (0.5, 1), (0.75, 2), (0.5, 0)):
                try:
                    f = run_one(k, S, D, n, jd, frac, K, ja=ja)
                except ValueError:      # D too close to a neighbour
                    f = None
                if f is None:
                    continue
                res[n]['runs'] += 1
                if f >= 0:
                    res[n]['fire'] += 1
        print('k=%d S=%d %s n=%2d (n mod 7 = %d): fire %d of %d'
              % (k, S, D, n, n % 7, res[n]['fire'], res[n]['runs']))
        sys.stdout.flush()
