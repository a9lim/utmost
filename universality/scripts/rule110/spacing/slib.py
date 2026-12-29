"""Spacing lane: exact runs of packets against close-packed Ebar clusters,
checked against the clean model (isolated two-body collisions composed in
time order, every one run exactly in the CA).

Coordinates are st's: an instance is (name, v), v = (vt, vx) a translation
of the glider's reference.  phi(v) = 2 vt - 3 vx.  An A-family glider's phi
is exact; an Ebar's is a residue mod 84.  The class of an Ebar against an A
is phi(v_Ebar) - phi(v_A) mod 84 (tag lane convention; crossing classes
10, 24, 66, 80, absorbing 38, 52).

Configurations of two Ebars: v2 - v1 = w, ether-consistent
(wx + 4 wt = 7 mod 14), modulo the Ebar period (30, -8).  The exact
invariant L(w) = 4 wt + 15 wx is 15 times the separation in the Ebar's
frame, so sep = L / 15 cells (reference to reference).  d = phi(w) mod 84 is
the tag lane's phase difference.  Moving Ebar2 by (3, 2), the A's own
period, keeps every class and adds 42 to L (2.8 cells): for each d there is
one configuration every 2.8 cells.

clean(objs): the clean-model prediction.  Repeatedly the adjacent pair that
meets first is run alone, exactly, from well before contact, and replaced
by its products.  Every outcome of this is a composition of isolated
two-body collisions.

compare(exact field, predicted objects): cell-by-cell on the trusted window,
so close objects (which identify() merges into one defect) compare exactly.
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ('swap', 'supply', 'source', 'tag'):
    sys.path.insert(0, os.path.join(HERE, '..', d))
import st                      # noqa: E402
import lib2                    # noqa: E402,F401  (registers E4..E8)
from st import LIB, canon      # noqa: E402


def phi(v):
    return 2 * v[0] - 3 * v[1]


def m_of(name):
    G = LIB[name]
    return abs(phi((G.p, G.d)))


def vel(name):
    G = LIB[name]
    return G.d / G.p


def Lsep(w):
    return 4 * w[0] + 15 * w[1]


def pair_vectors(Lmin, Lmax):
    """{d: [w sorted by L]} for Ebar2 - Ebar1, canonical wt in [0, 30)."""
    out = {}
    for wt in range(30):
        for wx in range(-200, 400):
            if (wx + 4 * wt - 7) % 14:
                continue
            w = (wt, wx)
            L = Lsep(w)
            if Lmin <= L <= Lmax:
                out.setdefault(phi(w) % 84, []).append(w)
    for d in out:
        out[d].sort(key=Lsep)
    return out


def A_at(phase):
    """The A whose exact phi is `phase`."""
    vt = (2 * phase) % 3
    vx = (2 * vt - phase) // 3
    assert phi((vt, vx)) == phase
    return (vt, vx)


def A_for_class(c, vE, back=210):
    """An A at class c against the Ebar at vE, about back/3 cells left."""
    P = phi(vE)
    p = P - c
    while p < P + back:
        p += 84
    return A_at(p)


def at_time(name, v, t):
    """The representative of instance v with vt <= t, as large as possible."""
    G = LIB[name]
    k = (t - v[0]) // G.p
    return (v[0] + k * G.p, v[1] + k * G.d)


class Field(st.Field):
    """st.Field with a relaxed overlap check: cores need only be `minsep`
    cells apart at t0 (st's is 14), ethers consistent."""

    def __init__(self, items, t0, margin, minsep=1):
        self.items = items
        self.t0 = t0
        cores = [st.core_at(g, v, t0) for g, v in items]
        for (a1, b1), (a2, b2) in zip(cores, cores[1:]):
            if a2 < b1 + minsep:
                raise ValueError('instances overlap at t0')
        for (g1, v1), (g2, v2) in zip(items, items[1:]):
            if (st.left_phase(g1, v1) + LIB[g1].width) % 14 != st.left_phase(g2, v2):
                raise ValueError('ether mismatch %s %s' % ((g1, v1), (g2, v2)))
        self.x_lo = cores[0][0] - margin
        self.x_hi = cores[-1][1] + margin
        cuts = [(b1 + a2) // 2 for (a1, b1), (a2, b2) in zip(cores, cores[1:])]
        bounds = [self.x_lo] + cuts + [self.x_hi]
        row = []
        for i, (g, v) in enumerate(items):
            c, _, _ = st.instance_cells(g, v, t0, bounds[i], bounds[i + 1])
            row.append(c)
        self.row = ''.join(row)
        self.t = t0
        self.W = len(self.row)
        self.x = st.from_str(self.row)
        self.mask = (1 << self.W) - 1
        self.trust = 0


def expected(items, t, x_lo, x_hi):
    """Cells [x_lo, x_hi) at time t of the predicted instances, or None if
    their cores overlap or their ethers disagree."""
    items = sorted(items, key=lambda gv: st.core_at(gv[0], gv[1], t)[0])
    cores = [st.core_at(g, v, t) for g, v in items]
    for (a1, b1), (a2, b2) in zip(cores, cores[1:]):
        if a2 < b1:
            return None
    for (g1, v1), (g2, v2) in zip(items, items[1:]):
        if (st.left_phase(g1, v1) + LIB[g1].width) % 14 != st.left_phase(g2, v2):
            return None
    if not items:
        return None
    cuts = [(b1 + a2) // 2 for (a1, b1), (a2, b2) in zip(cores, cores[1:])]
    bounds = [x_lo] + cuts + [x_hi]
    out = []
    for i, (g, v) in enumerate(items):
        lo, hi = max(bounds[i], x_lo), min(bounds[i + 1], x_hi)
        if hi > lo:
            c, _, _ = st.instance_cells(g, v, t, lo, hi)
            out.append(c)
    return ''.join(out)


def matches(f, items):
    """Does field f's trusted window equal the predicted instances?"""
    lo = f.trust + 2
    hi = f.W - f.trust - 2
    exp = expected(items, f.t, lo + f.x_lo, hi + f.x_lo)
    if exp is None:
        return None
    return f.string()[lo:hi] == exp


# ---------------------------------------------------------------- clean model

_cache = {}


def isolated(g1, v1, g2, v2):
    """Products of g1 at v1 (left) meeting g2 at v2 (right), alone, exact:
    ([(name, v)], settled).  Cached by collision class (translation)."""
    key = (g1, g2, st.klass(g1, v1, g2, v2))
    if key in _cache:
        (u1, u2, outs, ok) = _cache[key]
        # translation taking (u1, u2) to (v1, v2) mod the two periods
        P1 = (LIB[g1].p, LIB[g1].d)
        P2 = (LIB[g2].p, LIB[g2].d)
        dv = ((v2[0] - v1[0]) - (u2[0] - u1[0]), (v2[1] - v1[1]) - (u2[1] - u1[1]))
        det = P1[0] * P2[1] - P1[1] * P2[0]
        a = (dv[0] * P2[1] - dv[1] * P2[0])
        assert a % det == 0, (key, dv)
        a //= det
        tr = (v1[0] - u1[0] + a * P1[0], v1[1] - u1[1] + a * P1[1])
        return [(n, None if v is None else canon(n, (v[0] + tr[0], v[1] + tr[1])))
                for n, v in outs], ok
    G1, G2 = LIB[g1], LIB[g2]
    rel = vel(g1) - vel(g2)
    assert rel > 0
    # start where they are ~60 cells apart
    tmeet = meet_time(g1, v1, g2, v2)
    ts = int(tmeet - 70 / rel) - max(G1.p, G2.p)
    w1, w2 = at_time(g1, v1, ts), at_time(g2, v2, ts)
    t0 = max(w1[0], w2[0])
    T = int(140 / rel) + 600
    f = Field([(g1, w1), (g2, w2)], t0, margin=2 * T + 1200, minsep=14)
    f.run(T)
    a = f.identify()
    f.run(420)
    b = f.identify()
    sa = sorted((n, v) for n, v, _ in a)
    sb = sorted((n, v) for n, v, _ in b)
    ok = sa == sb and all(v is not None for n, v in sb)
    outs = [(n, v) for n, v, _ in b]
    _cache[key] = (v1, v2, outs, ok)
    return outs, ok


def ref_x(name, v, t):
    a, b = st.core_at(name, v, t)
    return (a + b) / 2


def meet_time(g1, v1, g2, v2, t=0):
    """When the reference centres of g1 (left, faster right) and g2 meet."""
    x1, x2 = ref_x(g1, v1, t), ref_x(g2, v2, t)
    return t + (x2 - x1) / (vel(g1) - vel(g2))


def order(objs, t):
    return sorted(objs, key=lambda gv: ref_x(gv[0], gv[1], t))


def clean(objs, tmax=20000, maxev=40):
    """Clean-model products of objs [(name, v)]: (products, events, status).
    status 'ok', 'unsettled', 'unknown' (a product with no type), or
    'overlap' (two meetings within one interaction time: not isolated even
    in the model)."""
    objs = list(objs)
    events = []
    t = 0
    for _ in range(maxev):
        # order is kept by construction: the input is left to right and an
        # isolated run's products come back left to right
        best = None
        for i in range(len(objs) - 1):
            (g1, v1), (g2, v2) = objs[i], objs[i + 1]
            if g1.startswith('?') or g2.startswith('?'):
                return objs, events, 'unknown'
            if vel(g1) <= vel(g2):
                continue
            tm = meet_time(g1, v1, g2, v2, t)
            if best is None or tm < best[0]:
                best = (tm, i)
        if best is None or best[0] > tmax:
            return objs, events, 'ok'
        tm, i = best
        (g1, v1), (g2, v2) = objs[i], objs[i + 1]
        outs, ok = isolated(g1, v1, g2, v2)
        events.append(((g1, g2, st.klass(g1, v1, g2, v2)), [n for n, v in outs], round(tm)))
        if not ok:
            return objs, events, 'unsettled'
        objs[i:i + 2] = outs
        t = max(t, int(tm))
    return objs, events, 'maxev'


# ---------------------------------------------------------------- exact

def exact(items, T=None, settle=500):
    """Run items (left to right) exactly until everything has separated.
    Returns the field (at the final time) and its identify() list."""
    t0 = max(v[0] for g, v in items)
    span = st.core_at(*items[-1], t0)[1] - st.core_at(*items[0], t0)[0]
    T = T or int(span / 0.9) + settle
    f = Field(items, t0, margin=2 * T + 600, minsep=1)
    f.run(T)
    return f, f.identify()


def describe(objs, ref):
    """Readable products: name and, for each, phi relative to ref (exact for
    A-family, mod m otherwise), plus L against the first Ebar-speed one."""
    out = []
    for n, v in objs:
        if v is None:
            out.append(n)
            continue
        m = m_of(n)
        p = phi(v) - ref
        out.append('%s@%d' % (n, p if m == 0 else p % m))
    return ' '.join(out)



def stable_together(objs, T=150):
    """Are these same-speed instances a stable configuration on their own
    (built at some time with cores apart, run T steps, unchanged)?"""
    t0s = max(v[0] for n, v in objs)
    for t0 in range(t0s, t0s + 60):
        it = sorted([(n, at_time(n, v, t0)) for n, v in objs],
                    key=lambda gv: st.core_at(gv[0], gv[1], t0)[0])
        try:
            f = Field(it, max(v[0] for n, v in it), margin=2 * T + 1400, minsep=1)
        except ValueError:
            continue
        f.run(T)
        return bool(matches(f, it))
    return False


def unstable_groups(pred, near=40):
    """Groups of adjacent same-speed predicted products within `near` cells
    of each other that are not stable together."""
    t = 5000
    objs = sorted(pred, key=lambda gv: ref_x(gv[0], gv[1], t))
    bad = []
    i = 0
    while i < len(objs):
        j = i
        while (j + 1 < len(objs) and abs(vel(objs[j + 1][0]) - vel(objs[i][0])) < 1e-9
               and st.core_at(*objs[j + 1], t)[0] - st.core_at(*objs[j], t)[1] < near):
            j += 1
        if j > i and not stable_together(objs[i:j + 1]):
            bad.append(objs[i:j + 1])
        i = j + 1
    return bad


def label(items, f):
    """same / unstable-out / NEAR / clean-<status>, with the clean
    prediction and events.  unstable-out: the clean products include close
    same-speed objects that are not stable together, so the clean model
    predicts its own breakdown and the exact debris is whatever that is.
    NEAR: the clean products are stable and the exact run disagrees, i.e.
    the collisions themselves are not isolated."""
    pred, ev, status = clean(items)
    if status != 'ok':
        return 'clean-' + status, pred, ev
    if matches(f, pred):
        return 'same', pred, ev
    if unstable_groups(pred):
        return 'unstable-out', pred, ev
    return 'NEAR', pred, ev
