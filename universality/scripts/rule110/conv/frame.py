"""Glider-level picture of a converter in its own frame: every DT-th row
from T0 for NROWS rows, window [x0 + X t / T, +WIDTH) (absolute cells) with
the converter's period (T, X); ether cells '.', the rest '#', 2 cells per
character.

python3 -I frame.py STATE SEED J T0 PT PX X0REL WIDTH DT NROWS
  X0REL: window start relative to the converter's left edge at T0
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import convlib as C
import period as PER
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'left'))
from spacetime import mask_row       # noqa: E402


def picture(state, junk, T0, PT, PX, x0rel, width, dt, nrows, squeeze=2):
    times = [T0 + j * dt for j in range(nrows)]
    row, i = C.make(state, junk, L=T0 + dt * nrows + 6000)
    snaps, n = C.evolve(row, times)
    lo, hi, ids = PER.locate(snaps[T0], n, T0, i)
    x0 = lo + x0rel
    out = []
    for j, t in enumerate(times):
        xs = x0 + (PX * (t - T0)) // PT
        xv = snaps[t]
        b1 = n - 1 - (xs + width + 40 - 1)
        if b1 < 0:
            xv <<= -b1
            b1 = 0
        w = (xv >> b1) & ((1 << (width + 80)) - 1)
        s = format(w, '0%db' % (width + 80))       # cells xs-40 .. xs+width+39
        m = mask_row(s, 40, 40 + width)
        if squeeze > 1:
            m = ['#' if '#' in m[k:k + squeeze] else '.' for k in range(0, len(m), squeeze)]
        out.append('%6d %6d ' % (t, xs) + ''.join(m))
    return '\n'.join(out)


if __name__ == '__main__':
    state = int(sys.argv[1])
    junk = PER.junk_of(sys.argv[2], int(sys.argv[3]))
    T0, PT, PX, x0rel, width, dt, nrows = (int(a) for a in sys.argv[4:11])
    print(picture(state, junk, T0, PT, PX, x0rel, width, dt, nrows))
