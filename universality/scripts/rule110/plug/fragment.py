"""Two fragments in a locked (period-7) stream built on Cook's gun's own
increments.

The gun's A's differ by g = (77, -20), so as a word the pristine stream is
uniform class 2 (vR - vL = -g, phi = 38).  Displace every seventh A by a
vector u with phi(u) = 28: its two gaps become -g -+ u, classes 0 and 4, so
the word is (2, 2, 2, 2, 2, 4, 0).  Its 7-period locks the plug's turn
alignment, and only the pair at turn positions 1, 2 has to be good: at
alignment r (the first A to reach the plug sits at word position r) the
prediction is plugged for r = 3 ((2, 4)) and r = 5 ((0, 2)), leaking for
the other five.  At r = 3 the turns are D-loop turns (gap 1 = 2), so the
halt channel of haltD.py should work: one D1 into gap n fires for
n = 5 (mod 7), and the new plug inherits alignment r + n + 2 = r (mod 7).

No payload is known that makes this stream (the supply lane's SAT finds no
gun-frame object of period 7 in 27 cells); it is a target, written down so
that a period-7 maker could be checked against it.

python3 -I fragment.py plug      # every alignment r
python3 -I fragment.py halt [r]  # D1 into gap n = 0..13 at alignment r
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import plib
from plib import st, Field, place_right, finite_row, Run, phi, kclass
from srclib import probe_run

G = (-77, 20)            # vR - vL for consecutive gun A's
# the displacement of every seventh A: phi(U) = 14 delta.  delta = 2 gives
# the word (2, 2, 2, 2, 2, 4, 0); delta = 3 (U an ether-lattice vector,
# a 14-cell shift) gives (2, 2, 2, 2, 2, 5, 5).
DELTA = int(os.environ.get('DELTA', '2'))
U = {2: (-1, -10), 3: (0, -14), 4: (0, -28)}[DELTA]
assert phi(U) == 14 * DELTA


def red(v):
    """v mod (3, 2), with 0 <= dt < 3 (A world lines are (3, 2)-periodic)."""
    q = v[0] // 3
    return (v[0] - 3 * q, v[1] - 2 * q)


WORD_V = [red(G)] * 5 + [red((G[0] + U[0], G[1] + U[1])),
                         red((G[0] - U[0], G[1] - U[1]))]
WORD = [kclass(w) for w in WORD_V]
assert WORD == [2] * 5 + [(2 + DELTA) % 6, (2 - DELTA) % 6], WORD


def gap_vectors(r, n):
    """n gap vectors from the plug outwards at alignment r."""
    return [WORD_V[(r + i) % 7] for i in range(n)]


def train(vecs, v0):
    """A's from the plug outwards: A_0 at v0, A_{i+1} = A_i - vecs[i];
    returned left to right."""
    vs = [v0]
    for w in vecs:
        t, x = vs[-1]
        vs.append((t - w[0], x - w[1]))
    return [('A', v) for v in vs[::-1]]


def plugged(r, NA=60, probe_off=30, tail=10):
    items = train(gap_vectors(r, NA - 1), (0, 0))
    vC = place_right('A', items[-1][1], 'C2', 0, 30, t0=2)
    items.append(('C2', vC))
    t0 = max(v[0] for g, v in items)
    a, b = st.core_at('C2', vC, t0)
    _, xa, _ = st.instance_cells('A', items[tail][1], t0, 0, 0)
    T = int(1.5 * (a - xa))
    f = Field(items, t0, margin=T + 200)
    devs, last, first = probe_run(f, b + probe_off, T)
    return first


def halt(r, n, jd, NA=80, wall_gap=60):
    """Old C2 plug at alignment r; D1 into gap n (time-phase jd); the rest
    of the word continues upstream from A_{n+1}."""
    down_vecs = gap_vectors(r, n)                 # A_0 .. A_n
    down = train(down_vecs, (0, 0))               # left to right
    # A_{n+1} and beyond: continue the word from position r + n + 1
    up_vecs = [WORD_V[(r + n + 1 + i) % 7] for i in range(NA - n - 2)]
    # place A_{n+1} left of A_n by the word's vector (its exact position is
    # irrelevant, it is eaten by the D1); then the D between, ether fixed
    # by re-placing the downstream train right of the D.
    vAn = down[0][1]
    w = WORD_V[(r + n) % 7]
    vA1 = (vAn[0] - w[0], vAn[1] - w[1])
    up = train(up_vecs, vA1)
    t0 = 12
    vD = place_right('A', vA1, 'D1', jd, 40, t0=t0)
    vR = place_right('D1', vD, 'A', 0, 30, t0=t0)
    shift = (vR[0] - vAn[0], vR[1] - vAn[1])
    down = [('A', (v[0] + shift[0], v[1] + shift[1])) for g, v in down]
    vC = place_right('A', down[-1][1], 'C2', 0, 30, t0=t0)
    seq = up + [('D1', vD)] + down + [('C2', vC)]
    t0 = max(t0, max(v[0] for g, v in seq))
    row, xc = finite_row(seq, t0, lead=300, wall_gap=wall_gap)
    rr = Run(row, xc, t0)
    T = int(1.5 * 71 * (NA - 4))
    while rr.t - t0 < T and rr.fire is None:
        rr.step(50)
    return None if rr.fire is None else rr.fire - t0


if __name__ == '__main__':
    mode = sys.argv[1]
    print('word', WORD, 'vectors', WORD_V)
    if mode == 'plug':
        for r in range(7):
            ww = WORD[r:] + WORD[:r]
            pred = (ww[1], ww[2]) in plib.srclib.G_PAIRS
            first = plugged(r)
            print('alignment r=%d turn gaps %s: predicted %s, %s'
                  % (r, ww, 'plugged' if pred else 'leaks',
                     'dark' if first is None else 'leak at step %d' % first))
    else:
        r = int(sys.argv[2]) if len(sys.argv) > 2 else 3
        for n in range(14):
            fires = 0
            runs = 0
            for jd in range(0, 10, 2):
                try:
                    f = halt(r, n, jd)
                except ValueError:
                    continue
                runs += 1
                fires += f is not None
            print('r=%d D1 in gap n=%2d (n mod 7 = %d): fire %d of %d'
                  % (r, n, n % 7, fires, runs))
            sys.stdout.flush()
