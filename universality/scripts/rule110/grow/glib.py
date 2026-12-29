"""Growth lane: whole read-and-write cycles in the exact CA.

Left to right: K single A leaders at phase gap g (the spacing lane's read
point), a unary tape of Ebars (d = 21, separations L in 15ths of a cell),
then nB F blanks at a uniform spacing.  Data cross the tape and turn blanks
into chars; the written chars' separations are read back exactly.

Conventions are slib's: phi(v) = 2 vt - 3 vx; class of B against A is
phi(v_B) - phi(v_A) mod 84 for Ebar and F (F's period (36, -4) has phi 84).
An X datum leaves the last char with phi(D) = phi(Ebar_last) - 59 (class
80, then eps = 21), so the first datum's class at blank 0 is
phi(F0) - phi(Ebar_last) + 59.
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'spacing'))
import slib                    # noqa: E402
import st                      # noqa: E402
import readpt                  # noqa: E402
import multi                   # noqa: E402
from st import LIB             # noqa: E402


def phi(v):
    return 2 * v[0] - 3 * v[1]


def inst_with_phi(name, p, xmin, t0):
    """Instance of `name` with exact phi = p whose core starts at or after
    xmin at time t0 (shifting by the ether vector (3, 2), phi 0)."""
    v = slib.A_at(p)   # some vector with phi = p
    # move by k (3, 2) until the core is right of xmin
    k = 0
    while True:
        w = st.canon(name, (v[0] + 3 * k, v[1] + 2 * k))
        a, b = st.core_at(name, w, t0)
        if a >= xmin:
            break
        k += 1 if a < xmin else -1
    # step back while still right of xmin (smallest such)
    while True:
        w2 = st.canon(name, (v[0] + 3 * (k - 1), v[1] + 2 * (k - 1)))
        a2, b2 = st.core_at(name, w2, t0)
        if a2 >= xmin:
            k -= 1
            w = w2
        else:
            break
    return w


def blanks(last, cB, nB, gap_cells, t0, first_gap=60, name='F', s=0):
    """nB blanks after the Ebar instance `last`: blank 0 at class cB against
    an X datum leaving `last`, then each next blank at phi + sF with
    sF = 81 (mod 84) so every datum meets its blank at cB, gap_cells apart
    (the spacing vector is (0, gap) with gap = 1 mod 28 cells)."""
    assert gap_cells % 28 == 1, 'blank gap must be 1 mod 28 for constant class'
    p0 = phi(last) - 59 + cB
    a, b = st.core_at('Ebar', last, t0)
    # ether: left_phase(F) = left_phase(Ebar) + 7 (mod 14) <=> phi = phi(Ebar) + 7 mod 14
    while (p0 - phi(last) - 7) % 14:
        p0 += 84   # never needed when cB = 10 mod 14; kept as a guard
    v0 = inst_with_phi(name, p0, b + first_gap, t0)
    out = [(name, v0)]
    for k in range(1, nB):
        # spacing vector (0, gap) + s (3, 2): same phase step, s ether steps wider
        v = (v0[0] + 3 * s * k, v0[1] + k * (gap_cells + 2 * s))
        out.append((name, st.canon(name, v)))
    return out


def cycle_items(g, c1, K, Ls, cB=38, nB=12, gap_cells=57, t0=None, s=0):
    items = tape_items(g, c1, K, Ls)
    t0 = t0 if t0 is not None else max(v[0] for n, v in items)
    last = items[-1][1]
    return items + blanks(last, cB, nB, gap_cells, t0, s=s), t0


def pair_vector(d, L):
    """Ebar2 - Ebar1 with phase difference d and separation L (15ths of a
    cell), wt in [0, 30), ether-consistent; None if there is none."""
    for wt in range(30):
        if (L - 4 * wt) % 15:
            continue
        wx = (L - 4 * wt) // 15
        if (wx + 4 * wt - 7) % 14:
            continue
        if phi((wt, wx)) % 84 == d:
            return (wt, wx)
    return None


def tape_items(g, c1, K, Ls, ds=None, back=210):
    """readpt.tape_items without its range limit on L."""
    v1 = (0, 0)
    vA0 = slib.A_for_class(c1, v1, back=back)
    p0 = slib.phi(vA0)
    As = [('A', slib.A_at(p0 + k * g)) for k in range(K - 1, -1, -1)]
    chars = [('Ebar', v1)]
    v = v1
    ds = ds or [21] * len(Ls)
    for L, d in zip(Ls, ds):
        w = pair_vector(d, L)
        if w is None:
            raise ValueError('no (d, L) = (%d, %d)' % (d, L))
        v = st.canon('Ebar', (v[0] + w[0], v[1] + w[1]))
        chars.append(('Ebar', v))
    return As + chars


def run(items, T, t0=None):
    t0 = t0 if t0 is not None else max(v[0] for n, v in items)
    f = slib.Field(items, t0, margin=2 * T + 800, minsep=1)
    f.run(T)
    return f, f.identify()


def ebars(out):
    """Ebar instances in an identify() list, left to right."""
    return [(n, v, ab) for n, v, ab in out if n == 'Ebar']


def seps(out):
    """[(L, d)] between consecutive Ebars (only Ebars adjacent in the list,
    i.e. no other defect between them)."""
    res = []
    for (n1, v1, ab1), (n2, v2, ab2) in zip(out, out[1:]):
        if n1 == 'Ebar' and n2 == 'Ebar':
            w = (v2[0] - v1[0], v2[1] - v1[1])
            res.append((slib.Lsep(w), slib.phi(w) % 84))
        else:
            res.append(None)
    return res


def nval(L):
    """n with L = 273 + 42 n (d = 21), or the raw L if not on that grid."""
    q, r = divmod(L - 273, 42)
    return q if r == 0 else 'L%d' % L


def replay(items, K, maxev=20000):
    """multi.replay with the products' vectors kept: events are
    (t, tag1, g1, tag2, g2, class, [(tag, name, v)])."""
    objs = []
    for i, (n, v) in enumerate(items):
        tg = ('a%d' % (K - 1 - i)) if (n == 'A' and i < K) else ('c%d' % (i - K + 1))
        objs.append((n, st.canon(n, v), tg))
    t = 0
    evs = []
    for _ in range(maxev):
        best = None
        for i in range(len(objs) - 1):
            (g1, v1, _), (g2, v2, _) = objs[i], objs[i + 1]
            if g1 not in LIB or g2 not in LIB or slib.vel(g1) <= slib.vel(g2):
                continue
            tm = slib.meet_time(g1, v1, g2, v2, t)
            if best is None or tm < best[0]:
                best = (tm, i)
        if best is None:
            return evs, objs, True
        tm, i = best
        (g1, v1, t1), (g2, v2, t2) = objs[i], objs[i + 1]
        outs, ok = slib.isolated(g1, v1, g2, v2)
        new = []
        for n, v in outs:
            fam = LIB[n].fam if n in LIB else '?'
            if fam == 'A':
                tg = t1 if LIB[g1].fam == 'A' else t1 + '*'
            elif n in LIB and slib.vel(n) < -0.3:
                tg = t2 if slib.vel(g2) < -0.3 else t1 + '<' if LIB[g1].fam != 'A' else t2 + '<'
            else:
                tg = t2 if LIB[g1].fam == 'A' else t1 + '+' + t2
            new.append((n, v, tg))
        cls = (slib.phi(v2) - slib.phi(v1)) % slib.m_of(g2) if LIB[g1].fam == 'A' else None
        evs.append((int(tm), t1, g1, t2, g2, cls, new))
        objs[i:i + 2] = new
        t = max(t, int(tm))
        if not ok:
            return evs, objs, False
    return evs, objs, False


def written(evs):
    """Chars written from blanks, in order: [(tag, v, datum tag, class, t)]."""
    out = []
    for tm, t1, g1, t2, g2, cls, new in evs:
        if g1 == 'A' and g2 in ('F', 'E3', 'E4') and any(n == 'Ebar' for n, v, tg in new):
            for n, v, tg in new:
                if n == 'Ebar':
                    out.append((tg, v, t1, cls, tm))
    return out


def sep(v1, v2):
    w = (v2[0] - v1[0], v2[1] - v1[1])
    return slib.Lsep(w), slib.phi(w) % 84
