"""Gliders as world lines in Rule 110 ether, for collision bookkeeping.

Conventions (as in ../left/r110.py): a row is a string, cell p is s[p] and
bit p of an int, p grows to the right; one step is
x -> (x | x>>1) & ~(x<<1 & x & x>>1).  Global ether:
    ether(t, x) = ES[(x + 4 t) mod 14],   ES = 00010011011111,
so ether(t + 1, x) = ether(t, x + 4) and the ether's lattice L is generated
by A = (3, 2) and B = (4, -2) in (t, x).

A *glider type* g has a reference: its word (ES-phase ether, core, ether)
placed at x = 0 at t = 0, so its left ether is the global ether.  Every
instance of g is the reference translated by a vector v = (vt, vx) in Z^2,
defined modulo g's period (p, d).  `canon(g, v)` reduces v mod the period.

`Field` builds the row at a time t0 from a list of instances (g, v), left
to right, checks that adjacent ethers agree (Cook widths), runs it, and
`identify` reads every defect back as an instance (g, v) by matching the
defect's core against the reference's p phases.  Unknown defects are
auto-registered as new types when they are periodic under one of Cook's
glider periods (found by evolving them alone in ether).

Collision class of two instances (g1, v1), (g2, v2): (v2 - v1) reduced
mod the lattice spanned by both periods (`klass`).  Two pairs in the same
class are the same collision up to a common translation.
"""
import os
import sys
from math import gcd

ES = '00010011011111'
EROT = {(ES * 2)[r:r + 14]: r for r in range(14)}


def step(x, mask):
    a = x << 1
    c = x >> 1
    return (x | c) & ~(a & x & c) & mask


def to_str(x, W):
    return format(x, '0%db' % W)[::-1] if W else ''


def from_str(s):
    return int(s[::-1], 2) if s else 0


def ether_cell(t, x, ox=0, ot=0, w=0):
    """Cell x at time t of the global ether translated by (ot, ox), then its
    part right of a width-w defect (shifted w cells right)."""
    return ES[(x - ox - w + 4 * (t - ot)) % 14]


def phase_at(s, i):
    """phi with s[i + k] = ES[(i + k - phi) % 14] for k < 14, or None."""
    r = EROT.get(s[i:i + 14])
    return None if r is None else (i - r) % 14


def defects(s, lo, hi, minrun=8):
    """(start, end, phase_left, phase_right, width) between ether patches,
    as ../left/r110.py (patch = >= minrun consecutive window starts of one
    phase).  Cells start..end-1 are covered by neither patch's windows."""
    ph = [None] * len(s)
    for i in range(lo, hi - 13):
        ph[i] = phase_at(s, i)
    patches = []
    i = lo
    while i <= hi - 14:
        if ph[i] is None:
            i += 1
            continue
        j = i
        while j + 1 <= hi - 14 and ph[j + 1] == ph[i]:
            j += 1
        if j - i + 1 >= minrun:
            patches.append((i, j, ph[i]))
        i = j + 1
    out = []
    for (a1, b1, p1), (a2, b2, p2) in zip(patches, patches[1:]):
        out.append((b1 + 14, a2, p1, p2, (p2 - p1) % 14))
    return out, patches


# ---------------------------------------------------------------- lattices

def hnf(vs):
    """Basis ((a, b), (0, c)) with a, c > 0 of the lattice spanned by vs."""
    vs = [tuple(v) for v in vs if v != (0, 0)]
    # gcd on first coordinate
    rows = [list(v) for v in vs]
    while sum(1 for r in rows if r[0] != 0) > 1:
        rows.sort(key=lambda r: (r[0] == 0, abs(r[0])))
        piv = rows[0]
        for r in rows[1:]:
            if r[0]:
                q = r[0] // piv[0]
                r[0] -= q * piv[0]
                r[1] -= q * piv[1]
    rows.sort(key=lambda r: (r[0] == 0, abs(r[0])))
    a, b = rows[0]
    if a < 0:
        a, b = -a, -b
    c = 0
    for r in rows[1:]:
        c = gcd(c, r[1])
    return (a, b), (0, c)


def reduce(v, basis):
    (a, b), (_, c) = basis
    k = v[0] // a
    t, x = v[0] - k * a, v[1] - k * b
    if c:
        x %= c
    return (t, x)


# ---------------------------------------------------------------- library

PERIODS = [  # Cook 2004 Fig. 5 families (p, d), small first
    ('A', 3, 2), ('B', 4, -2), ('Bbar', 12, -6), ('C', 7, 0), ('D', 10, 2),
    ('E', 15, -4), ('Ebar', 30, -8), ('F', 36, -4), ('G', 42, -14),
    ('H', 92, -18)]

PAD = 14 * 12


class GType:
    def __init__(self, name, core, p, d, fam, width=None):
        self.name, self.core, self.p, self.d, self.fam = name, core, p, d, fam
        # reference word: ES ether (left phase 0 at x = 0), core, ether
        L = len(core)
        self.word = None
        prs = range(14) if width is None else [(L - width) % 14]
        for pr in prs:
            s = ES * (PAD // 14) + core + ether_word(pr, PAD)
            if periodic(s, p, d):
                self.word = s
                break
        if self.word is None:
            raise ValueError('not periodic: %s %r (%d,%d)' % (name, core, p, d))
        s = self.word
        self.width = (phase_at(s, len(s) - 14) - phase_at(s, 0)) % 14
        # phases: evolve, record core cells and offsets (absolute coords)
        self.phase = []
        rows = evolve_rows(s, p, pad=PAD + 14 * (p // 3 + 4))
        for j in range(p):
            row, x0 = rows[j]
            ds, _ = defects(row, 0, len(row))
            assert len(ds) == 1, (name, j, ds)
            a, b, pl, pr_, w = ds[0]
            assert w == self.width
            self.phase.append((row[a:b], (a - pl) % 14, a + x0))
        self.key = {}
        for j, (c, al, a) in enumerate(self.phase):
            self.key.setdefault((c, al, self.width), []).append(j)

    def __repr__(self):
        return '%s(w%d,%d,%d)' % (self.name, self.width, self.p, self.d)


def ether_word(phase, n):
    """n cells continuing ether whose cell 0 has rotation `phase`."""
    return (ES * (n // 14 + 3))[phase:phase + n]


def evolve_rows(s, T, pad=None):
    """Evolve a word with ether at both ends exactly for T steps, its ends
    extended with ether.  Returns [(row_t, x0_t)] for t = 0..T with row_t
    covering cells x0_t .. (absolute, word's cell 0 at x = 0)."""
    pad = pad if pad is not None else 14 * (T // 14 + 3)
    pl = phase_at(s, 0)
    pr = phase_at(s, len(s) - 14)
    left = ''.join(ES[(x - pl) % 14] for x in range(-pad, 0))
    n = len(s)
    right = ''.join(ES[(x - pr) % 14] for x in range(n, n + pad))
    full = left + s + right
    W = len(full)
    x = from_str(full)
    m = (1 << W) - 1
    out = []
    for t in range(T + 1):
        lo = t + 1
        out.append((to_str(x, W)[lo:W - lo], -pad + lo))
        x = step(x, m)
    return out


def periodic(s, p, d):
    rows = evolve_rows(s, p, pad=14 * (p // 14 + 4))
    r0, x0 = rows[0]
    rp, xp = rows[p]
    # cell x of row p should equal cell x - d of row 0
    a = max(x0 + d, xp)
    b = min(x0 + d + len(r0), xp + len(rp))
    if b - a < len(s):
        return False
    return rp[a - xp:b - xp] == r0[a - d - x0:b - d - x0]


LIB = {}
FAMNAME = {}


def register(name, core, fam, width=None):
    p, d = {f: (p, d) for f, p, d in PERIODS}[fam]
    g = GType(name, core, p, d, fam, width)
    LIB[name] = g
    return g


# Cook's gliders: cores verified periodic from t = 0 by ../wall/lib.py
# (core placed right after ES-phase ether, right phase found by search).
for _n, _c, _f, _w in [('A', '0', 'A', 6), ('B', '0', 'B', 8),
                       ('Bbar', '010111001100', 'Bbar', 4), ('C1', '000', 'C', 9),
                       ('C2', '1', 'C', 3), ('C3', '0110', 'C', 11),
                       ('D1', '1', 'D', 11), ('D2', '010', 'D', 5),
                       ('E1', '1', 'E', 5), ('E2', '0110000', 'E', 13),
                       ('E3', '1111100011', 'E', 7), ('Ebar', '100', 'Ebar', 7),
                       ('F', '0011', 'F', 1), ('G1', '0010110000', 'G', 10)]:
    register(_n, _c, _f, _w)


def settle_register(name, insert, fam, T=200):
    """Register the glider that ES*k + insert + ES*k settles into."""
    s = ES * 40 + insert + ES * 40
    rows = evolve_rows(s, T, pad=14 * (T // 14 + 3))
    row, x0 = rows[T]
    ds, _ = defects(row, 0, len(row))
    assert len(ds) == 1, ds
    a, b, pl, pr, w = ds[0]
    i0 = a
    while (i0 - pl) % 14:
        i0 -= 1
    g = GType(name, row[i0:b], *{f: (p, d) for f, p, d in PERIODS}[fam], fam, w)
    LIB[name] = g
    return g


def row_register(name, s, fam, T=0):
    """Register the single defect of row s (ether at both ends), after T
    steps."""
    rows = evolve_rows(s, T, pad=14 * (T // 14 + 3))
    row, x0 = rows[T]
    ds, _ = defects(row, 0, len(row))
    assert len(ds) == 1, ds
    a, b, pl, pr, w = ds[0]
    i0 = a
    while (i0 - pl) % 14:
        i0 -= 1
    g = GType(name, row[i0:b], *{f: (p, d) for f, p, d in PERIODS}[fam], fam, w)
    LIB[name] = g
    return g


settle_register('A4', '0000000101', 'A')   # Cook's compact A^4 (left lane)
# Martinez et al.'s canonical staircase A^n and B^n in EM ether
_EM = '11111000100110'
for _k in (2, 3, 4):
    row_register('A%ds' % _k, _EM * 12 + '111110' * _k + _EM * 12, 'A')


def canon(g, v):
    g = LIB[g] if isinstance(g, str) else g
    k = v[0] // g.p
    return (v[0] - k * g.p, v[1] - k * g.d)


def klass(g1, v1, g2, v2):
    g1 = LIB[g1] if isinstance(g1, str) else g1
    g2 = LIB[g2] if isinstance(g2, str) else g2
    basis = hnf([(g1.p, g1.d), (g2.p, g2.d)])
    return reduce((v2[0] - v1[0], v2[1] - v1[1]), basis)


# ---------------------------------------------------------------- fields

def instance_cells(g, v, t, x_lo, x_hi):
    """Cells [x_lo, x_hi) at time t of instance (g, v) alone in ether."""
    g = LIB[g] if isinstance(g, str) else g
    tau = t - v[0]
    k, j = divmod(tau, g.p)
    core, al, a = g.phase[j]
    # reference at time tau: phase j shifted k*d; then translated by v
    shift = k * g.d + v[1]
    a_abs = a + shift
    out = []
    for x in range(x_lo, x_hi):
        if x < a_abs:
            out.append(ether_cell(t, x, v[1], v[0], 0))
        elif x < a_abs + len(core):
            out.append(core[x - a_abs])
        else:
            out.append(ether_cell(t, x, v[1], v[0], g.width))
    return ''.join(out), a_abs, a_abs + len(core)


def left_phase(g, v):
    """Ether phase (mod 14) left of instance v, as an offset: the instance's
    left ether is the global ether translated by v."""
    return (v[1] + 4 * v[0]) % 14   # ether translated by v == global shifted


class Field:
    """A row at time t0 holding instances, left to right, ether between.
    Left of everything: the global ether translated by `base` (vt, vx)."""

    def __init__(self, items, t0, margin=None, T=0):
        self.items = items
        self.t0 = t0
        cores = []
        for g, v in items:
            _, a, b = instance_cells(g, v, t0, 0, 0)
            cores.append((a, b))
        for (a1, b1), (a2, b2) in zip(cores, cores[1:]):
            if a2 < b1 + 14:
                raise ValueError('instances overlap at t0: %s %s' % ((a1, b1), (a2, b2)))
        # consistency of ethers: right ether of i == left ether of i+1
        for (g1, v1), (g2, v2) in zip(items, items[1:]):
            G1 = LIB[g1] if isinstance(g1, str) else g1
            if (left_phase(g1, v1) + G1.width) % 14 != left_phase(g2, v2):
                raise ValueError('ether mismatch between %s and %s' % ((g1, v1), (g2, v2)))
        margin = margin if margin is not None else T + 200
        self.x_lo = cores[0][0] - margin
        self.x_hi = cores[-1][1] + margin
        cuts = [(b1 + a2) // 2 for (a1, b1), (a2, b2) in zip(cores, cores[1:])]
        bounds = [self.x_lo] + cuts + [self.x_hi]
        row = []
        for i, (g, v) in enumerate(items):
            c, _, _ = instance_cells(g, v, t0, bounds[i], bounds[i + 1])
            row.append(c)
        self.row = ''.join(row)
        self.t = t0
        self.W = len(self.row)
        self.x = from_str(self.row)
        self.mask = (1 << self.W) - 1
        self.trust = 0     # cells within `trust` of either end are not exact

    def run(self, n):
        for _ in range(n):
            self.x = step(self.x, self.mask)
        self.t += n
        self.trust += n
        return self

    def string(self):
        return to_str(self.x, self.W)

    def identify(self, lo=None, hi=None, register_new=True):
        """Instances in the trusted window at the current time:
        [(name, v, (a, b))], unknown defects as ('?w%d', None, (a, b))."""
        s = self.string()
        lo = self.trust + 2 if lo is None else lo
        hi = self.W - self.trust - 2 if hi is None else hi
        ds, _ = defects(s, lo, hi)
        out = []
        for a, b, pl, pr, w in ds:
            core = s[a:b]
            al = (a - pl) % 14
            hit = None
            for g in LIB.values():
                js = g.key.get((core, al, w))
                if js:
                    j = js[0]
                    _, _, ra = g.phase[j]
                    v = (self.t - j, (a + self.x_lo) - ra)
                    hit = (g.name, canon(g, v), (a + self.x_lo, b + self.x_lo))
                    break
            if hit is None and register_new:
                g = auto_register(s, a, b, pl, pr)
                if g is not None:
                    js = g.key.get((core, al, w))
                    if js:
                        j = js[0]
                        _, _, ra = g.phase[j]
                        v = (self.t - j, (a + self.x_lo) - ra)
                        hit = (g.name, canon(g, v), (a + self.x_lo, b + self.x_lo))
            if hit is None:
                hit = ('?w%d' % w, None, (a + self.x_lo, b + self.x_lo))
            out.append(hit)
        return out


_auto = {}


def auto_register(s, a, b, pl, pr):
    """Make a glider type of the defect s[a:b] (left patch phase pl, width
    (pr - pl) mod 14) if it is periodic under one of Cook's periods: re-cut
    it after ES-phase ether and test each family."""
    w = (pr - pl) % 14
    i0 = a
    while (i0 - pl) % 14:
        i0 -= 1
    if i0 < 0 or b + 28 > len(s):
        return None
    c = s[i0:b]
    for fam, p, d in PERIODS:
        key = (fam, c, w)
        if key in _auto:
            return _auto[key]
        name = '%s~w%d#%d' % (fam, w, len(_auto))
        try:
            g = GType(name, c, p, d, fam, w)
        except (ValueError, AssertionError):
            continue
        LIB[name] = g
        _auto[key] = g
        return g
    return None


def run_items(items, T, t0=None, settle=0):
    """Build items at t0 (default: the latest vt among them), run T steps,
    identify."""
    if t0 is None:
        t0 = max(v[0] for g, v in items)
    f = Field(items, t0, T=T + settle)
    f.run(T)
    return f, f.identify()




def core_at(g, v, t):
    """(start, end) of instance (g, v)'s core cells at time t."""
    _, a, b = instance_cells(g, v, t, 0, 0)
    return a, b


def chain(spec, t0=None):
    """Instances left to right from spec [(name, j, gap)]: glider `name` at
    time-phase j (v_t = j), its core starting at least `gap` cells after the
    previous core's end at time t0 (default max j), ethers consistent.  The
    first instance has v_x = 0 (gap ignored)."""
    t0 = max(j for n, j, g in spec) if t0 is None else t0
    items = []
    prev_end = None
    lp = None
    for name, j, gap in spec:
        G = LIB[name]
        if not items:
            v = (j, 0)
        else:
            x = prev_end + gap - 400
            while True:
                if (x + 4 * j) % 14 == lp % 14:
                    a, b = core_at(G, (j, x), t0)
                    if a >= prev_end + gap:
                        break
                x += 1
            v = (j, x)
        items.append((name, v))
        a, b = core_at(G, v, t0)
        prev_end = max(a, b)
        lp = (v[1] + 4 * v[0] + G.width) % 14
    return items, t0


def kAE(vA, vE):
    """Cook-style phase k in Z/6 of an Ebar at vE against an A at vA:
    psi = 2 dt - 3 dx = 10 + 14 k (mod 84) for adjacent A | Ebar; crossing
    for k in {0, 1, 4, 5}, absorbed (E2) for k in {2, 3}."""
    psi = (2 * (vE[0] - vA[0]) - 3 * (vE[1] - vA[1])) % 84
    return psi
