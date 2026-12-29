"""Shared helpers for the dressing lane: Cook's gun with any number of
gliders ahead of it (left) and behind it (right), run on a finite row
(zeros on both sides, the wall lane's `W` at the right end), viewed in the
gun's frame.

Conventions are the wall lane's (`wall/lib.py`): a row is a string, cell p
is s[p], one step is gunarr.step on int(row, 2) (the row grows to the left
as Rule 110 eats the zeros there, so indices shift by `off`).

build(items, T): items left to right, each ('g', name, j, gap) as in
wall/lib.compose (glider `name` evolved j steps, at least `gap` ether cells
after the previous item); exactly one item has name 'gun'.  Returns the row
and the index of the gun's core (the 41-cell block) at t = 0.  At t = 77 k
the core starts at g0 - 20 k (plus the growth offset).
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ('program', 'wall', 'source', 'swap'):
    sys.path.insert(0, os.path.join(HERE, '..', d))
import gunarr                                    # noqa: E402
from lib import glider_word as _gw, SPEC, WORDS  # noqa: E402,F401
from gliders import ether_word, phase_of         # noqa: E402
from srclib import identify_str, a_gaps, kclass  # noqa: E402,F401
import st                                        # noqa: E402
from st import LIB, canon                        # noqa: E402

CORE = 41
step = gunarr.step


def glider_word(name, j=0):
    """wall/lib.glider_word, falling back to the swap lane's st library (for
    A2s, A3s, A4s, A4 and auto-registered types): 28 ether cells, the core
    at phase j, 28 ether cells."""
    if name in WORDS:
        return _gw(name, j)
    g = LIB[name]
    _, a, b = st.instance_cells(g, (0, 0), j % g.p, 0, 0)
    w, a2, b2 = st.instance_cells(g, (0, 0), j % g.p, a - 28, b + 28)
    return w


def period_of(name):
    return SPEC[name][0] if name in SPEC else LIB[name].p


def build(items, T, lead=None, tail=None):
    lead = T + 400 if lead is None else lead
    tail = int(0.7 * T) + 600 if tail is None else tail
    row = ''
    r = None
    pos = []
    for name_j_gap in items:
        _, name, j, gap = name_j_gap
        g = glider_word(name, j)
        pl = phase_of(g[:14])
        if r is None:
            row = ether_word((pl - lead) % 14, lead)
            pos.append(len(row))
            row += g
        else:
            f = gap
            while (r + f) % 14 != pl:
                f += 1
            row += ether_word(r, f)
            pos.append(len(row))
            row += g
        r = (phase_of(g[-14:]) + 14) % 14
    f = tail
    while (r + f) % 14 != 3:
        f += 1
    row += ether_word(r, f + 1)
    assert row[-1] == '1'
    gi = [i for i, it in enumerate(items) if it[1] == 'gun']
    assert len(gi) == 1
    return row, pos[gi[0]] + 28, pos


class Run:
    """A row stepped in place; snapshots in the gun's frame at t = 77 k."""

    def __init__(self, row, g0):
        self.W = len(row)
        self.x = int(row, 2)
        self.t = 0
        self.g0 = g0

    def advance(self, n):
        x = self.x
        for _ in range(n):
            x = step(x)
        self.x = x
        self.t += n

    def string(self):
        Wt = max(self.W, self.x.bit_length())
        return format(self.x, '0%db' % Wt), Wt - self.W

    def gpos(self):
        """Index (in the current string) of the gun core's first cell, exact
        when t is a multiple of 77."""
        s, off = self.string()
        return s, self.g0 - 20 * (self.t // 77) + off

    def window(self, left, right):
        s, g = self.gpos()
        return s[g - left:g + right]


def gun_period(r, K, left, right, every=77):
    """Advance r over K gun periods, returning the smallest gun-frame period
    of the window [gun - left, gun + right] (None if none below K // 2) and
    the windows."""
    wins = [r.window(left, right)]
    for _ in range(K):
        r.advance(every)
        wins.append(r.window(left, right))
    for p in range(1, K // 2 + 1):
        if all(wins[i] == wins[i + p] for i in range(len(wins) - p)):
            return p, wins
    return None, wins


def ident(s, t, lo, hi, minrun=3):
    """srclib.identify_str with a smaller ether-patch minimum, so the gun's
    B stream (18.5 cells apart, about 5 clean windows between B's) is
    resolved: [(name, v, (a, b))]."""
    ds, _ = st.defects(s, lo, hi, minrun)
    out = []
    for a, b, pl, pr, w in ds:
        core = s[a:b]
        al = (a - pl) % 14
        hit = None
        for g in list(LIB.values()):
            js = g.key.get((core, al, w))
            if js:
                j = js[0]
                _, _, ra = g.phase[j]
                v = (t - j, a - ra)
                hit = (g.name, canon(g, v), (a, b))
                break
        if hit is None:
            hit = ('?w%d' % w, None, (a, b))
        out.append(hit)
    return out


def ids_rel(r, left, right, minrun=3):
    """Identified defects in [gun - left, gun + right], positions relative
    to the gun core's first cell: [(name, v, a, b)]."""
    s, g = r.gpos()
    lo, hi = max(0, g - left), min(len(s), g + right)
    out = []
    for name, v, (a, b) in ident(s, r.t, lo, hi, minrun):
        out.append((name, v, a - g, b - g))
    return out


def gun_alive(r, span=60):
    """Is Cook's core at the expected place?  (Window at a gun period
    compared with the pristine gun's core.)  Only meaningful at t = 77 k."""
    s, g = r.gpos()
    return s[g:g + CORE] == WORDS['gun'][28:28 + CORE]


def stream_ks(r, lo, hi):
    """Gap classes k of single A's between gun + lo and gun + hi."""
    s, g = r.gpos()
    ids = identify_str(s, r.t, 0, g + lo, min(len(s) - 40, g + hi))
    return a_gaps(ids), ids


def ids_lab(r, lo, hi, minrun=3):
    """Identified defects at the current time between gun0 + lo and
    gun0 + hi (lab frame, relative to the gun core's t = 0 position)."""
    s, off = r.string()
    a0, b0 = max(0, r.g0 + off + lo), min(len(s), r.g0 + off + hi)
    return [(n, v, a - r.g0 - off, b - r.g0 - off)
            for n, v, (a, b) in ident(s, r.t, a0, b0, minrun)]


def parse(spec):
    """'name:j:gap,name:j:gap,...' -> build items."""
    items = []
    for tok in spec.split(','):
        n, j, g = tok.split(':')
        items.append(('g', n, int(j), int(g)))
    return items


CORE_STR = WORDS['gun'][28:28 + CORE]


def find_guns(r, left, right, steps=77):
    """Copies of Cook's gun near the expected gun position: advance r by
    `steps` (one gun period), searching every step for the canonical core
    string (the core at t = 0 of the reference word) in [gun0(t) - left,
    gun0(t) + right], where gun0 is where an undisturbed gun would be.
    Returns [(time shift s mod 77, offset from the undisturbed gun)].
    An undisturbed gun gives [(0, 0)].  Leaves r advanced by `steps`."""
    hits = []
    for i in range(steps):
        s, off = r.string()
        tt = r.t
        # undisturbed core position at time tt (exact at multiples of 77)
        k, rem = divmod(tt, 77)
        g = r.g0 - 20 * k + off
        lo = max(0, g - left)
        hi = min(len(s), g + right)
        j = s.find(CORE_STR, lo, hi)
        while j >= 0:
            hits.append((rem, j - g))
            j = s.find(CORE_STR, j + 1, hi)
        r.advance(1)
    return hits


def build_tight(items, T, lead=None, tail=None):
    """Like build, but `gap` counts ether cells between consecutive cores
    (the 28-cell ether margins of the stored words are dropped, as in
    supply/tight.py), so objects can start right next to the gun's core.
    Each gap is raised by up to 13 cells to match ether phases.  Returns
    (row, index of the gun core's first cell at t = 0, [core starts])."""
    from lib import trim
    lead = T + 400 if lead is None else lead
    tail = int(0.7 * T) + 600 if tail is None else tail
    row = ''
    r = None
    pos = []
    g0 = None
    for _, name, j, gap in items:
        w = glider_word(name, j)
        if name == 'gun':
            assert j == 0
        pl = phase_of(w[:14])
        core = w[28:-28]
        if r is None:
            row = ether_word((pl - lead) % 14, lead)
        else:
            f = gap
            while (r + f) % 14 != pl:
                f += 1
            row += ether_word(r, f)
        pos.append(len(row))
        if name == 'gun':
            g0 = len(row)
        row += core
        r = phase_of(w[-28:-14])
    f = tail
    while (r + f) % 14 != 3:
        f += 1
    row += ether_word(r, f + 1)
    assert row[-1] == '1'
    return row, g0, pos


def _ether_rot(s, i):
    """Rotation (as gliders.phase_of) of cell i if s[i - 14:i] is ether."""
    if i < 14:
        return None
    p = phase_of(s[i - 14:i])
    return None if p is None else p % 14


def insert(r, side, X, jx, d, tail=None):
    """A new Run made from run r at its current time by inserting glider X
    (evolved jx steps, core only) about d cells from the undisturbed gun's
    core: side 'behind' puts X's core d cells right of core start + CORE,
    re-cutting the ether after it (whatever lay right of the insertion is
    replaced by fresh ether and a wall); side 'ahead' puts X's core end d
    cells left of the core start, re-making the ether left of it.  Ether
    phases are matched by moving X further out (up to 13 cells, or past
    non-ether cells).  Returns (Run, distance actually used)."""
    s, off = r.string()
    k, rem = divmod(r.t, 77)
    g = r.g0 - 20 * k + off - (20 * rem) // 77
    w = glider_word(X, jx)
    pl = phase_of(w[:14])
    pr = phase_of(w[-28:-14])
    core = w[28:-28]
    if side == 'behind':
        a = g + CORE + d
        while _ether_rot(s, a) != pl:
            a += 1
        tail = int(0.7 * len(s)) if tail is None else tail
        f = tail
        while (pr + f) % 14 != 3:
            f += 1
        row = s[:a] + core + ether_word(pr, f + 1)
        nr = Run(row, r.g0 + off)
        nr.t = r.t
        return nr, a - g - CORE
    else:
        b = g - d
        # cell b is the first cell after X's core: needs rotation pr there
        while _ether_rot(s, b + 14) is None or (_ether_rot(s, b + 14) - 14) % 14 != pr:
            b -= 1
        lead = b
        left = ether_word((pl - lead) % 14, lead)
        row = left + core + s[b:]
        delta = len(left) + len(core) - b
        nr = Run(row, r.g0 + off + delta)
        nr.t = r.t
        return nr, g - b
