"""Shared helpers for the plug lane (rule110-plug.md).

Gliders are placed as world lines with the swap lane's st.py (cell p grows
to the right, instance (g, v) = reference translated by v = (vt, vx)), then
the row is cut into a finite row on a 0 background: ether on the left (its
end becomes the front), a W wall on the right (ether cut at an odd phase q,
the wall lane's one wall).  The row is then run with ints, bit 0 = the
wall's cell, so absolute x = x_cut - bit for every step.

eventD (R110D63's event) as in the eventd lane: a row ending 0 1 1 whose
next row's final run of 1s has 0 0 in front.
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'source'))
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
import st                                            # noqa: E402
from st import LIB, Field                            # noqa: E402,F401
import srclib                                        # noqa: E402
from srclib import phi, kclass, wvec, place_right    # noqa: E402,F401

ES = st.ES


def stepw(x):
    """Rule 110 on an int whose bit 0 is the rightmost cell (zeros beyond)."""
    return (x ^ (x << 1)) | (x & ~(x >> 1))


def E_at(x, y):
    if x & 7 != 3:
        return False
    k = (~y & (y + 1)).bit_length() - 1
    return k >= 2 and (y >> k) & 3 == 0


def finite_row(items, t0, lead=300, wall_gap=60, q=3):
    """Items (left to right, as st.Field) at time t0 as a finite row: `lead`
    ether cells left of the first core, the wall `wall_gap` or more cells
    right of the last core, cut at an ether cell of phase q (odd: W).
    Returns (row_string, x_cut) with x_cut the wall cell's absolute x."""
    T = 0
    f = Field(items, t0, margin=lead + wall_gap + 60)
    s = f.string()
    g, v = items[-1]
    G = LIB[g] if isinstance(g, str) else g
    _, a, b = st.instance_cells(G, v, t0, 0, 0)
    x = b + wall_gap
    while (x - v[1] - G.width + 4 * (t0 - v[0])) % 14 != q:
        x += 1
    assert ES[q] == '1'
    g0, v0 = items[0]
    _, a0, b0 = st.instance_cells(g0, v0, t0, 0, 0)
    lo = a0 - lead - f.x_lo
    row = s[lo:x - f.x_lo + 1]
    assert row[-1] == '1'
    return row.lstrip('0'), x


class Run:
    """A finite row run step by step; x_cut is the wall's absolute x."""

    def __init__(self, row, x_cut, t0):
        self.x = int(row, 2)
        self.x_cut = x_cut
        self.t = t0
        self.fire = None

    def step(self, n=1):
        for _ in range(n):
            y = stepw(self.x)
            if self.fire is None and E_at(self.x, y):
                self.fire = self.t
            self.x = y
            self.t += 1
        return self

    def cell3(self, X):
        """Cells X, X+1, X+2 (absolute) as a 3-bit int."""
        b = self.x_cut - X - 2
        return (self.x >> b) & 7

    def string(self, X_lo):
        """Cells X_lo .. x_cut as a string."""
        n = self.x_cut - X_lo + 1
        return format(self.x & ((1 << n) - 1), '0%db' % n)

    def identify(self, X_lo, margin=40):
        """Gliders between X_lo and the wall (minus a margin)."""
        s = self.string(X_lo)
        return srclib.identify_str(s, self.t, x_lo=X_lo, lo=0,
                                   hi=len(s) - margin)


def uniform_stream(k, S, K, v_last=(0, 0)):
    """K single A's of class k, fixed-time spacing about S; the rightmost
    (first to arrive) at v_last.  Left to right."""
    w = wvec(k, S)
    return [('A', (v_last[0] - i * w[0], v_last[1] - i * w[1]))
            for i in range(K)][::-1]


def word_stream(ks, S, v_last=(0, 0)):
    """Single A's with gap classes ks listed from the right (ks[0] is the gap
    between the first and second A to arrive).  Left to right."""
    vs = [v_last]
    for k in ks:
        w = wvec(k, S)
        t, x = vs[-1]
        vs.append((t - w[0], x - w[1]))
    return [('A', v) for v in vs[::-1]]
