"""Shared tools for the tag lane: placement by phase, exact runs, readback.

Phases use phi(t, x) = 2t - 3x (supply lane's cascade.py).  An A's phi is
an exact integer (phi(3, 2) = 0); any other glider's is a residue mod
m = |phi(period)| (84 for Ebar and F, 42 for E^n, 14 for C, D).  Larger
phi is further left at a fixed time.

build(spec): spec is a list, left to right, of (name, phase, gap): for an
A-family glider `phase` is its exact phi, otherwise a residue mod m; `gap`
is the least number of cells between the previous core's end and this
core's start at t0.  Ether consistency is the mod-14 condition
phi_right = phi_left - 3 * width_left (mod 14), checked by st.Field.
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ('swap', 'supply', 'source'):
    sys.path.insert(0, os.path.join(HERE, '..', d))
import st                      # noqa: E402
import lib2                    # noqa: E402,F401  (registers E4..E8)
from st import LIB             # noqa: E402

def phi(v):
    return 2 * v[0] - 3 * v[1]


def m_of(name):
    G = LIB[name]
    return abs(phi((G.p, G.d)))


def place(name, phase, xmin, t0):
    """Instance v of `name` with the given phase whose core starts at the
    least x >= xmin at time t0 (A-family: the unique instance, xmin ignored
    except as a check)."""
    G = LIB[name]
    m = m_of(name)
    if m == 0:
        vt = (2 * phase) % 3
        vx = (2 * vt - phase) // 3
        assert phi((vt, vx)) == phase
        return (vt, vx)
    best = None
    for vt in range(G.p):
        # vx with 2 vt - 3 vx = phase mod m; vx steps by m/3 if 3 | m
        for vx in range(xmin - 400, xmin + 400):
            if (2 * vt - 3 * vx - phase) % m:
                continue
            a, b = st.core_at(G, (vt, vx), t0)
            if a >= xmin and (best is None or a < best[0]):
                best = (a, (vt, vx))
    return best[1]


def build(spec, t0=0):
    items = []
    prev_end = None
    for name, phase, gap in spec:
        xmin = -10 ** 9 if prev_end is None else prev_end + gap
        v = place(name, phase, xmin if prev_end is not None else 0, t0)
        a, b = st.core_at(LIB[name], v, t0)
        if prev_end is not None and a < prev_end + gap:
            raise ValueError('cannot place %s at phase %s: core at %d, need >= %d'
                             % (name, phase, a, prev_end + gap))
        items.append((name, v))
        prev_end = b
    return items, t0


def readback(out):
    """[(name, phase)] from identify output: exact phi for A-family,
    residue mod m otherwise."""
    res = []
    for n, v, ab in out:
        if v is None:
            res.append((n, None))
            continue
        m = m_of(n)
        res.append((n, phi(v) if m == 0 else phi(v) % m))
    return res


def run(items, t0, T, check=400):
    f = st.Field(items, t0, margin=2 * T + 2 * check + 300)
    f.run(T)
    a = readback(f.identify())
    f.run(check)
    b = readback(f.identify())
    return b, a == b
