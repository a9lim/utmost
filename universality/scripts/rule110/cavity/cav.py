"""Two Cook guns at one speed: gun 1 (left) and gun 2 (right) facing each
other across a cavity.  Gun 1's A's go right into the cavity, gun 2's B's go
left into it, and they annihilate pairwise; gun 1's B's leave left and gun
2's A's leave right (to the wall).

Conventions are the wall lane's (`../wall/lib.py`): a row is a string,
leftmost cell first, held as int(row, 2) so bit 0 is the rightmost cell
(the wall), and one step is `gunarr.step`.  Positions are string indices of
the row at t = 0, extended as the row grows on the left (`off`).

build(items) composes  [lead] gun [gap L] gun ... [payload] [wall]; items
are wall-lane compose items ('g', name, j, gap).  The gun word is
`ES*2 + core + ES*2` in the EM rotation, core 41 cells; a gun's core is
at word index + 28 and moves (77, -20).
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ('wall', 'swap', 'source', 'program'):
    sys.path.insert(0, os.path.join(HERE, '..', d))
from lib import compose, glider_word          # noqa: E402
import st                                       # noqa: E402
from srclib import identify_str                 # noqa: E402


def step(x):
    return (x ^ (x << 1)) | (x & ~(x >> 1))


GUNW = glider_word('gun', 0)


def build(items, T, tail=None, lead=None):
    """Row for items (first must be a gun) followed by ether and the wall.
    Returns row, list of gun core indices (gun items only, j = 0 ones exact;
    a gun at phase j > 0 has moved -20 j / 77 on average)."""
    lead = T + 400 if lead is None else lead
    tail = int(0.7 * T) + 600 if tail is None else tail
    row = compose(list(items) + [('wall', 3, tail)], lead=lead)
    return row, lead


def gun_cores(row, n, start=0):
    """String indices of the first n occurrences of the gun's core cells."""
    core = GUNW[28:-28]
    out = []
    i = start
    while len(out) < n:
        i = row.find(core, i)
        if i < 0:
            break
        out.append(i)
        i += 1
    return out


class Run:
    def __init__(self, row):
        self.row0 = row
        self.W = len(row)
        self.x = int(row, 2)
        self.t = 0

    def go(self, n):
        x = self.x
        for _ in range(n):
            x = step(x)
        self.x = x
        self.t += n
        return self

    def string(self):
        Wt = max(self.W, self.x.bit_length())
        off = Wt - self.W
        return format(self.x, '0%db' % Wt), off

    def objects(self, lo, hi):
        """identify_str over original-coordinate window [lo, hi):
        [(name, v, (a, b))] with a, b in original coordinates."""
        s, off = self.string()
        a0 = max(0, lo + off)
        b0 = min(len(s), hi + off)
        return identify_str(s, self.t, -off, a0, b0)

    def defects(self, lo, hi):
        s, off = self.string()
        a0 = max(0, lo + off)
        b0 = min(len(s), hi + off)
        ds, _ = st.defects(s, a0, b0)
        return [(a - off, b - off, w) for a, b, pl, pr, w in ds]


def gunpos(g0, t):
    return g0 - 20 * t / 77


def meet(run, g1, g2, n=77):
    """Advance `run` n steps (one gun period), returning the gun-frame
    meeting zone: (max over the period of the rightmost single A in the
    cavity, min over the period of the leftmost non-A defect right of it),
    both relative to gun 1's core.  g1, g2: gun core indices at t = 0."""
    hiA, loB = None, None
    for _ in range(n):
        p1 = g1 - 20 * run.t / 77
        p2 = g2 - 20 * run.t / 77
        objs = run.objects(int(p1) + 40, int(p2) - 40)
        xs = [ab[0] for nm, v, ab in objs if nm == 'A']
        if xs:
            a = max(xs)
            if hiA is None or a - p1 > hiA:
                hiA = a - p1
            rest = [ab[0] for nm, v, ab in objs if nm != 'A' and ab[0] > a]
            if rest:
                b = min(rest) - p1
                loB = b if loB is None or b < loB else loB
        run.go(1)
    return hiA, loB


def delete_run(s, lo, hi):
    """Replace s[lo:hi] by ether continuing s[lo-14:lo] (the cells right of
    hi must then continue it too: total width removed = 0 mod 14)."""
    from gliders import ether_word, phase_of
    ph = phase_of(s[lo - 14:lo])
    assert ph is not None, 'no ether left of the cut'
    fill = ether_word((ph + 14) % 14, hi - lo + 14)[:hi - lo]
    out = s[:lo] + fill + s[hi:]
    assert phase_of(out[hi:hi + 14]) is not None
    return out


def ether_cut(s, i, direction):
    """Nearest index j (moving `direction` = -1 or +1 from i) such that
    s[j:j + 28] is ether, so a cut at j or j + 28 is clean."""
    from gliders import phase_of
    j = i
    while True:
        w = s[j:j + 28]
        if len(w) == 28 and phase_of(w[:14]) is not None and w[:14] == w[14:]:
            return j
        j += direction


def gun_window(n, left, right):
    """A single Cook gun run n gun periods from the standard phase, cut to
    [core - left, core + right] at ether: its B train to the left and A
    train to the right, as a word with ether at both ends (registered in
    the wall lane's WORDS as 'gun@n' for compose).  Returns (name, offset
    of the core in the word)."""
    import lib
    name = 'gun@%d:%d:%d' % (n, left, right)
    if name in lib.WORDS:
        return name, lib.WORDS[name + '#core']
    T = 77 * n
    row, lead = build([('g', 'gun', 0, 0)], T)
    g0 = gun_cores(row, 1)[0]
    r = Run(row)
    r.go(T)
    s, off = r.string()
    c = g0 - 20 * n + off
    assert s[c:c + 41] == GUNW[28:-28], 'gun core not found after %d periods' % n
    a = ether_cut(s, c - left, -1)
    b = ether_cut(s, c + right, +1) + 28
    word = s[a:b]
    lib.WORDS[name] = word
    lib.SPEC[name] = (77, -20, None, None)
    lib.WORDS[name + '#core'] = c - a
    return name, c - a


def insert(s, p, gword):
    """Insert glider word gword (ether, core, ether) into the ether of row s
    at cell p: returns (new row, index of gword[0]-equivalent, shift d of
    everything right of the insertion).  s[p - 14:p + 28] must be ether."""
    from gliders import phase_of
    php = phase_of(s[p:p + 14])
    assert php is not None and phase_of(s[p - 14:p]) is not None, 'not ether at %d' % p
    a = 0
    while phase_of(gword[a:a + 14]) != php:
        a += 1
    psi = phase_of(gword[-14:])
    q = p
    while phase_of(s[q:q + 14]) != psi:
        q += 1
    assert q < p + 14
    new = s[:p] + gword[a:] + s[q:]
    return new, p - a, (len(gword) - a) - (q - p)


def find_gun(s, lo, hi):
    """Indices of the gun's phase-0 core string in s[lo:hi]."""
    core = GUNW[28:-28]
    out = []
    i = s.find(core, max(0, lo))
    while 0 <= i < hi:
        out.append(i)
        i = s.find(core, i + 1)
    return out


def register_st(name):
    """Make a swap-lane glider (st.LIB, e.g. 'A2s', 'A4') available to the
    wall lane's compose / glider_word, trimmed to 28-cell ether margins."""
    import lib
    if name in lib.WORDS:
        return name
    g = st.LIB[name]
    lib.WORDS[name] = lib.trim(g.word)
    lib.SPEC[name] = (g.p, g.d, g.width, g.core)
    return name
