"""ROM lane: B-family left-movers read a static Ebar tape.

Conventions are the swap lane's (st.py): an instance is (name, v), v =
(vt, vx) a translation of the glider's reference, x grows to the right.
slib's phi(v) = 2 vt - 3 vx and L(v) = 4 vt + 15 vx (15 times the shift in
the Ebar's frame, in cells).  An Ebar instance mod its period (30, -8) is
determined by (L, phi mod 84).

A *packet* is a group of same-speed left-movers (B family, speed -1/2)
travelling together, as a list [(name, v)] left to right.  `vs_ebar` runs
an Ebar (left) against a packet (right) in every class of the lattice
spanned by the Ebar's period and the packet's common period, exactly, and
returns the products.

The multiplier's products are registered under stable names:
  Ebar + B -> Bw10 Ebar Aw12      (Bw10 = swap's B~w10, Aw12 = A~w12)
  A + Bw10 -> Bw2,  (B Bbar) + Ebar -> Bw10 Ebar Aw4 A A
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ('swap', 'spacing', 'grow', 'literature', 'finite'):
    sys.path.insert(0, os.path.join(HERE, '..', d))
import st                      # noqa: E402
import lib2                    # noqa: E402,F401
import hreg                    # noqa: E402,F401
import catalog                 # noqa: E402
import slib                    # noqa: E402
from st import LIB             # noqa: E402

PER = {f: (p, d) for f, p, d in st.PERIODS}


def phi(v):
    return 2 * v[0] - 3 * v[1]


def Lval(v):
    return 4 * v[0] + 15 * v[1]


def reg(name, fam, w, core):
    if name in LIB:
        return LIB[name]
    p, d = PER[fam]
    g = st.GType(name, core, p, d, fam, w)
    LIB[name] = g
    st._auto[(fam, core, w)] = g
    return g


# stable names for the multiplier's products (cores from the swap catalog)
reg('Bw10', 'B', 10, '0001111101011')
reg('Aw12', 'A', 12, '011111000')
reg('Bw2', 'B', 2, '00010011011100')     # A + Bw10 -> Bw2 (dress lane)
reg('Aw4', 'A', 4, '0')                  # compact A^3, from (B Bbar) + Ebar


def vel(n):
    g = LIB[n]
    return g.d / g.p


def speed_kind(n):
    """'L' (B speed), 'E' (Ebar speed), 'R' (faster right than Ebar), 'S'
    (slower: G, between B and Ebar), '?' unknown."""
    if n.startswith('?'):
        return '?'
    v = vel(n)
    if abs(v + 0.5) < 1e-9:
        return 'L'
    if abs(v + 4 / 15) < 1e-9:
        return 'E'
    if v > -4 / 15:
        return 'R'
    return 'S'


def common_period(names):
    ps = set((LIB[n].p, LIB[n].d) for n in names)
    if ps <= {(4, -2)}:
        return (4, -2)
    if ps <= {(4, -2), (12, -6)}:
        return (12, -6)
    raise ValueError(ps)


def place_ebar_left(first, vfirst, j, gap, t0):
    """An Ebar at time phase j, ether consistent with `first` at vfirst,
    its core about `gap` cells left of first's core at t0."""
    a, b = st.core_at(first, vfirst, t0)
    lp = st.left_phase(first, vfirst)
    x = a + 200
    while True:
        if (x + 4 * j + 7 - lp) % 14 == 0:
            aa, bb = st.core_at('Ebar', (j, x), t0)
            if bb <= a - gap:
                return (j, x)
        x -= 1


def vs_ebar(packet, gap=40, K=None, T=None, check=420):
    """{class: (vE, products, settled)} for Ebar (left) + packet (right)."""
    names = [n for n, v in packet]
    P = common_period(names)
    basis = st.hnf([(30, -8), P])
    det = abs(30 * P[1] + 8 * P[0])
    ncls = det // 14
    t0 = max(v[0] for n, v in packet) + 30
    seen = {}
    span = st.core_at(*packet[-1], t0)[1] - st.core_at(*packet[0], t0)[0]
    T = T or int((gap + 14 * (ncls + 3) + span + 60) / (7 / 30)) + 700
    for j in range(30):
        for k in range(ncls + 3):
            vE = place_ebar_left(packet[0][0], packet[0][1], j, gap + 14 * k, t0)
            c = st.reduce((packet[0][1][0] - vE[0], packet[0][1][1] - vE[1]), basis)
            if c in seen:
                continue
            items = [('Ebar', vE)] + list(packet)
            out, ok = catalog.collide(items, T, check=check)
            seen[c] = (vE, out, ok)
        if len(seen) == ncls:
            break
    return seen


def split(out):
    """Products split by speed: (left-movers, Ebar-speed, right/slow, unknown)."""
    L, E, R, U = [], [], [], []
    for n, v in out:
        k = speed_kind(n)
        {'L': L, 'E': E, 'R': R, 'S': R, '?': U}[k].append((n, v))
    return L, E, R, U


def packet_key(packet):
    """Translation-invariant key of a same-speed packet: its members'
    names and pairwise offsets, from the cell pattern of the packet alone
    in ether over one common period (min over phases)."""
    names = [n for n, v in packet]
    P = common_period(names)
    t0 = max(v[0] for n, v in packet) + 60
    best = None
    for dt in range(P[0]):
        t = t0 + dt
        cores = [st.core_at(n, v, t) for n, v in packet]
        a0 = cores[0][0]
        # phase of each member at t and relative core start
        key = tuple((n, (t - v[0]) % LIB[n].p, a - a0) for (n, v), (a, b) in zip(packet, cores))
        # normalise the first member's phase to 0 by choosing dt: keep min
        if best is None or key < best:
            best = key
    return best
