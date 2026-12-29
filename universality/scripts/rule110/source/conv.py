"""A converter candidate in the front's stream: what comes out on its right?

Row (eventD lane's plug.make): the front's exact eventual pattern (state 3
or 4, depth 700), ether, junk 200 cells on, ether, a wall L cells further.
After T steps, the gliders between the junk's start - 2000 and the wall,
identified as world lines, and the gap classes k of consecutive single A's
(None where a neighbour is not a single A).

python3 -I conv.py STATE JUNK T [L]
  JUNK: a cell string, a glider name (C2, C1, Ebar, ...), or seed:J:s
        (the eventD lane's random junk: random.Random(s), J cells).
"""
import os
import sys
import random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'eventd'))
sys.path.insert(0, os.path.join(HERE, '..', 'left'))
from srclib import identify_str, a_gaps, good_cyclic   # noqa: E402
import plug                                            # noqa: E402
from r110 import GLIDERS                               # noqa: E402


def junk_of(spec):
    if spec.startswith('seed:'):
        _, J, s = spec.split(':')
        rnd = random.Random(int(s))
        return ''.join(rnd.choice('01') for _ in range(int(J)))
    if spec in GLIDERS:
        return GLIDERS[spec]
    return spec


def step(x):
    return (x ^ (x << 1)) | (x & ~(x >> 1))


def run(state, junk, T, L, times=None):
    row, i, probe = plug.make(state, junk, L=L)
    n = len(row)
    x = int(row, 2)
    # absolute x of a cell: string index in the initial row (wall fixed at
    # the right, so cell with bit b is at x = n - 1 - b at every time)
    snaps = {}
    times = set(times or [T])
    for t in range(T + 1):
        if t in times:
            snaps[t] = x
        x = step(x)
    out = {}
    for t, xv in snaps.items():
        W = xv.bit_length()
        s = format(xv, '0%db' % W)
        x_lo = n - W          # string index p -> absolute x = p + x_lo
        lo = max(0, (i - 2000) - x_lo)
        hi = len(s) - 30
        out[t] = identify_str(s, t, x_lo, lo, hi)
    return out, i


if __name__ == '__main__':
    state = int(sys.argv[1])
    junk = junk_of(sys.argv[2])
    T = int(sys.argv[3])
    L = int(sys.argv[4]) if len(sys.argv) > 4 else 8000
    out, i = run(state, junk, T, L)
    ids = out[T]
    print('junk at x =', i, 'len', len(junk))
    print([(n, a - i) for n, v, (a, b) in ids])
    ks = a_gaps(ids)
    print('A gap classes:', ks)
