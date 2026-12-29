"""Read a row next to the wall: the wall's type and the gliders to its left.

Row convention as in r110.py (bit b = cell -b, wall = lowest set bit).
wall_type(x): q = ether phase extrapolated from cells 20..47 left of the
wall onto the wall cell (stable cut boundaries have q in 3 7 9 11 13).
gliders(x): defect stretches (non-ether) classified by width and by
periodicity against the library's (p, d).
"""
from r110 import bits, defects
from gliders import phase_of, is_periodic, E
from lib import SPEC


def wall_bit(x):
    return (x & -x).bit_length() - 1


def ext_phase(x, b):
    """Phase index at bit b of the ether seen in the 14 cells bits
    [b+k, b+k+14) for the smallest k >= 20 where it is ether."""
    for k in range(20, 200):
        w = bits(x, b + k, b + k + 28)
        ph = phase_of(w[:14])
        if ph is not None and w[:14] == w[14:]:
            # leftmost cell of w is bit b+k+27, phase ph; bit b is 27+k cells right
            return (ph + 27 + k) % 14
    return None


def wall_type(x):
    w = wall_bit(x)
    return ext_phase(x, w)


def width_of(s):
    """Cook width of the stuff in word s (ether at both ends)."""
    pl = phase_of(s[:14])
    pr = phase_of(s[-14:])
    return ((pl + len(s) - 14) - pr) % 14


def classify_word(s):
    w = width_of(s)
    names = []
    for n, (p, d, wn, core) in SPEC.items():
        if wn == w and is_periodic(s, p, d):
            names.append(n)
    if 'Ebar' in names and is_periodic(s, 15, -4):
        names.remove('Ebar')
    return names or ['?w%d' % w]


def gliders(x, lo, hi):
    """List of (dist_from_lo_of_left_edge, names, width) from left to right."""
    out = []
    for a, b in defects(x, lo, hi):
        if a + 1 + 28 > hi or b - 28 < lo:
            continue
        s = bits(x, b - 28, a + 1 + 28)
        out.append((a - lo, classify_word(s), width_of(s)))
    return out
