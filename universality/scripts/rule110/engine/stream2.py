"""Exact periodic streams of gliders, built by placing translated copies.

A copy (name, tau, s) is the library glider `name` (lib.WORDS, ether
margins included) whose first cell sits at absolute cell s, evolved tau
steps (any integer: tau = q p + r with 0 <= r < p is evolved r steps and
moved q d cells, (p, d) the glider's period).

A stream with temporal period T is a list of base copies; copy i delayed
by k T (tau - k T) for every k. stream_row(base, T, lo, hi) builds the row
at time 0 on cells [lo, hi) from every copy whose glider lies near the
window, joining neighbouring copies at the midpoint between them after
checking that their ethers agree there. Columns and rows at later times
come from simulate().
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'wall'))
from lib import WORDS, SPEC              # noqa: E402
from gliders import ether_word, phase_of  # noqa: E402

_cache = {}


def _evolved(name, r):
    """(string, offset): the glider word evolved r steps, as a string whose
    first cell is at absolute offset `offset` relative to the word's
    original first cell. Exact (ether pads wider than the light cone)."""
    key = (name, r)
    if key in _cache:
        return _cache[key]
    w = WORDS[name]
    pad = 14 * (r // 14 + 3)
    pl = phase_of(w[:14]); pr = phase_of(w[-14:])
    full = ether_word((pl - pad) % 14, pad) + w + ether_word(pr % 14, pad)
    N = len(full)
    x = int(full, 2); m = (1 << N) - 1
    for _ in range(r):
        x = ((x ^ (x << 1)) | (x & ~(x >> 1))) & m
    s = format(x, '0%db' % N)
    # keep the exact middle: cells [r + 1, N - r - 1) of full
    out = s[r + 1:N - r - 1]
    _cache[key] = (out, -pad + r + 1)
    return _cache[key]


def copy_cells(name, tau, s):
    """(string, first_abs_cell) of the copy, ether at both ends."""
    p, d = SPEC[name][0], SPEC[name][1]
    q, r = divmod(tau, p)
    w, off = _evolved(name, r)
    return w, s + off + q * d


def center(name, tau, s):
    p, d = SPEC[name][0], SPEC[name][1]
    w = WORDS[name]
    return s + len(w) / 2 + tau * d / p


def fill(w, first, lo, hi):
    """Extend the ether word w (first cell at abs `first`) to [lo, hi)."""
    pl = phase_of(w[:14]); pr = phase_of(w[-14:])
    assert pl is not None and pr is not None
    left = first - lo
    if left >= 0:
        w = ether_word((pl - left) % 14, left) + w
    else:
        w = w[-left:]
    right = hi - (lo + len(w))
    if right >= 0:
        w = w + ether_word(pr % 14, right)
    else:
        w = w[:len(w) + right]
    return w


def copies_in(base, T, lo, hi, margin=60):
    out = []
    for (name, tau, s) in base:
        # k ranges over copies whose centre is within [lo - margin, hi + margin]
        p, d = SPEC[name][0], SPEC[name][1]
        v = -d / p        # > 0 for left movers: delayed copies sit to the right
        k0 = int((lo - margin - center(name, tau, s)) / (v * T)) - 2
        k1 = int((hi + margin - center(name, tau, s)) / (v * T)) + 2
        for k in range(k0, k1 + 1):
            c = center(name, tau - k * T, s)
            if lo - margin <= c <= hi + margin:
                out.append((c, name, tau - k * T, s))
    out.sort()
    return out


def stream_row(base, T, lo, hi, need=14):
    """Row at time 0 on [lo, hi); None if two neighbouring copies do not
    share at least `need` cells of the same ether between their centres."""
    r = _stream_row(base, T, lo - 150, hi + 150, need)
    return None if r is None else r[150:len(r) - 150]


def _stream_row(base, T, lo, hi, need):
    cps = copies_in(base, T, lo + 100, hi - 100, margin=60)
    if not cps:
        raise ValueError('no copies')
    rows = [fill(*copy_cells(n, tau, s), lo, hi) for (c, n, tau, s) in cps]
    cuts = []
    for i in range(len(cps) - 1):
        a = max(lo, int(cps[i][0])) - lo
        b = min(hi, int(cps[i + 1][0]) + 1) - lo
        best, run, bi = 0, 0, None
        for k in range(a, b):
            if rows[i][k] == rows[i + 1][k]:
                run += 1
                if run > best:
                    best, bi = run, k
            else:
                run = 0
        if best < need:
            return None
        cuts.append(bi - best // 2 + lo)
    row = []
    prev = lo
    for i, rw in enumerate(rows):
        nxt = cuts[i] if i < len(cuts) else hi
        row.append(rw[max(prev, lo) - lo:min(max(nxt, lo), hi) - lo])
        prev = nxt
    return ''.join(row)


def step_int(x, m):
    return ((x ^ (x << 1)) | (x & ~(x >> 1))) & m


def simulate(row, steps):
    """Rows 0..steps of `row` (ether at both ends), exact on the middle
    cells that are more than `steps` from either end."""
    n = len(row)
    x = int(row, 2); m = (1 << n) - 1
    out = [row]
    for _ in range(steps):
        x = step_int(x, m)
        out.append(format(x, '0%db' % n))
    return out


class EStream:
    """A T-periodic stream; columns X-1, X (relative to the window) over T
    steps, exact."""

    def __init__(self, base, T, X=0, width=None):
        self.base, self.T = base, T
        span = 2 * T + 100
        self.lo, self.hi = X - span, X + span
        self.row0 = stream_row(base, T, self.lo, self.hi)
        self.ok = self.row0 is not None
        if not self.ok:
            return
        rows = simulate(self.row0, 2 * T)
        self.rows = rows
        i = X - self.lo
        self.col = lambda j: [int(rows[t][i + j]) for t in range(2 * T + 1)]
        c = self.col(0)
        self.periodic = all(c[t] == c[t + T] for t in range(T))

    def columns(self, js):
        return {j: self.col(j)[:self.T] for j in js}

    def row_left(self, X, t=0):
        """Cells lo .. X (inclusive) at time t."""
        return self.rows[t][:X - self.lo + 1]
