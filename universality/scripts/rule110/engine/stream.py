"""Periodic streams of left-moving gliders in ether, as exact columns.

A stream is a spatially periodic row of gliders that all move with one
velocity (here the E family, (30, -8)). make_stream(unit) builds a long
row from a repeated unit of compose() items, checks that it is exactly
(30, -8)-periodic away from its ends (no interaction between neighbours),
and returns a Stream that gives the cells S(x, t) for any x in its middle
and any t, using S(x, t + 30) = S(x + 8, t).
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'wall'))
from lib import compose, WORDS, SPEC          # noqa: E402
from gliders import ether_word, phase_of, E    # noqa: E402


def F(l, c, r):
    return (c & (1 - l)) | (c ^ r)


def step_str(s):
    """One step of a finite string; the two end cells are lost."""
    return ''.join(str(F(int(s[i - 1]), int(s[i]), int(s[i + 1]))) for i in range(1, len(s) - 1))


def evolve_ints(row, steps):
    """Rows (as strings) after 0..steps steps of a string whose ends are
    ether, the ends extended by ether so that the middle is exact."""
    n = len(row)
    pad = 14 * (steps // 14 + 3)
    pl = phase_of(row[:14]); pr = phase_of(row[-14:])
    full = ether_word((pl - pad) % 14, pad) + row + ether_word((pr + 14) % 14, pad)
    N = len(full)
    x = int(full, 2); m = (1 << N) - 1
    out = []
    for t in range(steps + 1):
        s = format(x, '0%db' % N)
        out.append(s[pad:pad + n])
        x = ((x ^ (x << 1)) | (x & ~(x >> 1))) & m
    return out


class Stream:
    def __init__(self, unit, reps=40, lead=56):
        items = []
        for _ in range(reps):
            items += unit
        row = compose(items, lead=lead)
        # spatial period: length of one unit, measured from compose
        r1 = compose(unit * (reps // 2), lead=lead)
        r2 = compose(unit * (reps // 2 + 1), lead=lead)
        self.L = len(r2) - len(r1)
        self.row = row
        rows = evolve_ints(row, 30)
        self.rows = rows
        n = len(row)
        # check (30, -8) periodicity in the middle
        a, b = n // 4, 3 * n // 4
        self.ok_move = rows[30][a:b] == rows[0][a + 8:b + 8]
        self.ok_space = rows[0][a:b] == rows[0][a + self.L:b + self.L]
        self.mid = (a, b)

    def cell(self, x, t):
        """S(x, t), x an index into the row (x in the middle), t >= 0."""
        k, j = divmod(t, 30)
        xx = x + 8 * k
        a, b = self.mid
        # bring xx back into [a, a + L) using spatial periodicity
        xx = a + (xx - a) % self.L
        return int(self.rows[j][xx])

    def column(self, x, T, t0=0):
        return [self.cell(x, t0 + t) for t in range(T)]

    def period(self, x, Tmax=5000):
        col = self.column(x, 2 * Tmax)
        for T in range(1, Tmax):
            if all(col[t] == col[t + T] for t in range(Tmax)):
                return T
        return None

    def row_at(self, t, x_lo, x_hi):
        """Cells x_lo .. x_hi - 1 at time t (exact, via periodicity)."""
        return ''.join(str(self.cell(x, t)) for x in range(x_lo, x_hi))


if __name__ == '__main__':
    for ja in (0,):
        for jb in range(30):
            for gap in range(0, 30):
                st = Stream([('g', 'Ebar', ja, 0), ('g', 'Ebar', jb, gap)])
                if st.ok_move and st.ok_space:
                    x = st.mid[0] + 10
                    print(jb, gap, 'L', st.L, 'T', st.period(x))
