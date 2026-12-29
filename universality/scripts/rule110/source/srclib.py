"""Shared helpers for the source lane: uniform and periodic A trains placed
as world lines (swap lane's st.py conventions: cell p grows to the right,
instance (g, v) = reference translated by v = (vt, vx)).

Class of a pair of adjacent A's (left at vL, right at vR):
    phi = 2 dt - 3 dx  (mod 84),  (dt, dx) = vR - vL,
the kernel of phi is <(3, 2), (0, 28)>, the lattice every A collision class
in the C2 loop factors through (A + F and A + Ebar have 6 classes, A + E 3).
Ether consistency for two A's forces phi = 10 (mod 14), so a uniform train
is in one of six classes k = (phi - 10) / 14 in Z/6.
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
import st                                   # noqa: E402
from st import LIB, Field, step, canon      # noqa: E402,F401


def phi(w):
    return (2 * w[0] - 3 * w[1]) % 84


def kclass(w):
    p = phi(w)
    assert p % 14 == 10, (w, p)
    return (p - 10) // 14


def consistent(gL, vL, gR, vR):
    GL = LIB[gL]
    return (st.left_phase(gL, vL) + GL.width) % 14 == st.left_phase(gR, vR)


def place_right(gL, vL, gR, j, gap, t0=None):
    """Instance of gR at time-phase j, its core starting >= gap cells right
    of gL's core end at time t0 (default max of the two vt), ethers
    consistent."""
    GL, GR = LIB[gL], LIB[gR]
    t0 = max(vL[0], j) if t0 is None else t0
    _, a, b = st.instance_cells(GL, vL, t0, 0, 0)
    lp = (st.left_phase(gL, vL) + GL.width) % 14
    x = b + gap - 400
    while True:
        if (x + 4 * j) % 14 == lp:
            _, a2, b2 = st.instance_cells(GR, (j, x), t0, 0, 0)
            if a2 >= b + gap:
                return (j, x)
        x += 1


def train(w, K, v0=(0, 0)):
    """K A's, leftmost at v0, each next one translated by w (to the right)."""
    return [('A', (v0[0] + k * w[0], v0[1] + k * w[1])) for k in range(K)]


def wvec(k, S):
    """A translation (dt, dx) of class k with fixed-time spacing about S."""
    best = None
    for dt in range(3):
        for dx in range(S - 30, S + 30):
            w = (dt, dx)
            if phi(w) == 10 + 14 * k:
                sp = dx - 2 * dt / 3
                if best is None or abs(sp - S) < abs(best[1] - S):
                    best = (w, sp)
    return best[0]


def probe_run(f, probe_x, T, hook=None):
    """Run field f for T steps; count deviations from period 7 at three
    cells starting at absolute x = probe_x.  Returns (devs, last, first)."""
    p = probe_x - f.x_lo
    hist = []
    devs = 0
    last = first = None
    for t in range(T):
        hist.append((f.x >> p) & 7)
        if t >= 7 and hist[t] != hist[t - 7]:
            devs += 1
            last = t
            if first is None:
                first = t
        f.x = step(f.x, f.mask)
        f.t += 1
        f.trust += 1
        if hook:
            hook(f, t)
    return devs, last, first


def identify_str(s, t, x_lo=0, lo=0, hi=None):
    """Field.identify for a bare string s (cell p = s[p], absolute x = p +
    x_lo) at time t: [(name, v, (a, b))] with v canonical."""
    hi = len(s) if hi is None else hi
    ds, _ = st.defects(s, lo, hi)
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
                v = (t - j, (a + x_lo) - ra)
                hit = (g.name, canon(g, v), (a + x_lo, b + x_lo))
                break
        if hit is None:
            g = st.auto_register(s, a, b, pl, pr)
            if g is not None:
                js = g.key.get((core, al, w))
                if js:
                    j = js[0]
                    _, _, ra = g.phase[j]
                    v = (t - j, (a + x_lo) - ra)
                    hit = (g.name, canon(g, v), (a + x_lo, b + x_lo))
        if hit is None:
            hit = ('?w%d' % w, None, (a + x_lo, b + x_lo))
        out.append(hit)
    return out


def a_gaps(ids):
    """Classes k of the gaps between consecutive single A's in a list from
    identify (left to right); None where the neighbours are not both A."""
    ks = []
    for (n1, v1, _), (n2, v2, _) in zip(ids, ids[1:]):
        if n1 == 'A' and n2 == 'A':
            ks.append(kclass((v2[0] - v1[0], v2[1] - v1[1])))
        else:
            ks.append(None)
    return ks


G_PAIRS = ({(0, b) for b in range(6)} |
           {(1, 0), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5),
            (5, 0), (5, 1)})
"""Gap-class pairs (gap 1, gap 2 of a turn) for which one turn of the C2
loop absorbs its seven A's (turns.py table, the same at S = 70, 100, 170)."""


def good_cyclic(p):
    m = len(p)
    return all((p[i], p[(i + 1) % m]) in G_PAIRS for i in range(m))


def probe_times(f, probe_x, T):
    """Run field f for T steps; the times at which three cells at absolute
    x = probe_x deviate from period 7."""
    p = probe_x - f.x_lo
    hist = []
    out = []
    for t in range(T):
        hist.append((f.x >> p) & 7)
        if t >= 7 and hist[t] != hist[t - 7]:
            out.append(t)
        f.x = step(f.x, f.mask)
        f.t += 1
        f.trust += 1
    return out
