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
    if pl is None or pr is None:
        return None
    return ((pl + len(s) - 14) - pr) % 14


FAMILIES = [  # (name, p, d): Cook's periods, smallest first per velocity
    ('A', 3, 2), ('B', 4, -2), ('Bb', 12, -6), ('C', 7, 0), ('D', 10, 2),
    ('E', 15, -4), ('Ebar', 30, -8), ('F', 36, -4), ('G', 42, -14),
    ('H', 92, -18)]
A_BY_W = {6 * n % 14: 'A%d' % n if n > 1 else 'A' for n in range(6, 0, -1)}
NAMED = {('C', 9): 'C1', ('C', 3): 'C2', ('C', 11): 'C3', ('D', 11): 'D1',
         ('D', 5): 'D2', ('E', 5): 'E1', ('E', 13): 'E2', ('E', 7): 'E3',
         ('E', 1): 'E4', ('E', 9): 'E5', ('Ebar', 7): 'Ebar', ('F', 1): 'F',
         ('B', 8): 'B', ('Bb', 4): 'Bbar', ('G', 10): 'G1', ('G', 4): 'G2',
         ('G', 12): 'G3', ('G', 6): 'G4', ('H', 11): 'H'}


def classify_word(s):
    w = width_of(s)
    if w is None:
        return ['??']
    for fam, p, d in FAMILIES:
        if len(s) < 120 and is_periodic(s, p, d):
            if fam == 'A':
                return [A_BY_W.get(w, 'A?w%d' % w)]
            return [NAMED.get((fam, w), '%s?w%d' % (fam, w))]
    return ['?w%d' % w]


def gliders(x, lo, hi):
    """List of (dist_from_lo_of_left_edge, names, width) from left to right."""
    out = []
    for a, b in defects(x, lo, hi):
        if a + 1 + 28 > hi or b - 28 < lo:
            continue
        s = bits(x, b - 28, a + 1 + 28)
        out.append((a - lo, classify_word(s), width_of(s)))
    return out
