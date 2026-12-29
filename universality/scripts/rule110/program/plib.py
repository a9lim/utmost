"""Program lane helpers on top of the swap lane's st.py and the source lane's
train builder (copied conventions: cell p grows right, instance (g, v) =
reference translated by v = (vt, vx); class k of a uniform single-A train
w is (phi(w) - 10) / 14, phi = 2 dt - 3 dx mod 84)."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
import st                                   # noqa: E402
from st import LIB, Field, step, canon      # noqa: E402,F401
import catalog                               # noqa: E402,F401


def phi(w):
    return (2 * w[0] - 3 * w[1]) % 84


def kclass(w):
    p = phi(w)
    return (p - 10) // 14 if p % 14 == 10 else None


def wvec(k, S):
    best = None
    for dt in range(3):
        for dx in range(S - 30, S + 30):
            w = (dt, dx)
            if phi(w) == 10 + 14 * k:
                sp = dx - 2 * dt / 3
                if best is None or abs(sp - S) < abs(best[1] - S):
                    best = (w, sp)
    return best[0]


def train(w, K, v0=(0, 0)):
    return [('A', (v0[0] + k * w[0], v0[1] + k * w[1])) for k in range(K)]


def place_right(gL, vL, gR, j, gap, t0=None):
    """Instance of gR at time-phase j, core >= gap cells right of gL's core
    end at time t0, ethers consistent."""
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


def chain(items_spec, t0=None):
    """items_spec: [(name, j, gap)] placed left to right after the first,
    which is (name, v)."""
    items = [items_spec[0]]
    for name, j, gap in items_spec[1:]:
        gL, vL = items[-1]
        items.append((name, place_right(gL, vL, name, j, gap, t0)))
    return items


def ids_window(f, lo, hi):
    """identify restricted to absolute x in [lo, hi)."""
    a = max(f.trust + 2, lo - f.x_lo)
    b = min(f.W - f.trust - 2, hi - f.x_lo)
    if b - a < 40:
        return []
    return f.identify(a, b)
