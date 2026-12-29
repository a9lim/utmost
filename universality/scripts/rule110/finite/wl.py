"""The clean collision model with world lines: the phase-exact SRS.

srs.py writes the type-level system, where a pair x y may fire any of its
catalogued classes.  Here every object carries its world line v = (vt, vx)
(st.py's convention, canonical mod the object's period), so an adjacent
approaching pair has exactly one class, klass(x, vx, y, vy), and its
products come with their own world lines: the catalogue's run translated by
the vector that carries its inputs onto these.  What is still abstracted is
the order of events (any adjacent approaching pair may fire next) and
distance (an event is assumed isolated).  So this system over-approximates
the clean evolutions of the model as tightly as phases allow, and a type-
level loop that needs a class sequence the phases refuse is not a loop here.

    m = Model([base.pkl, comp1.pkl, ...])
    m.fire(x, vx, y, vy) -> [(name, v), ...] | None   (None: leaves the model)
    m.succ(word)         -> successor words (any adjacent approaching pair)
"""
import os
import pickle
import sys
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
for sub in ('swap', 'literature', 'source'):
    sys.path.insert(0, os.path.join(HERE, '..', sub))
sys.path.insert(0, HERE)
import st                     # noqa: E402
import lib2                   # noqa: E402,F401
import hreg                   # noqa: E402,F401
from lp import FIX            # noqa: E402


def canon_name(n):
    return n.replace('~', '_').replace('#', 'n')


class Model:
    def __init__(self, pkls, fixes=FIX):
        self.cat = {}
        info = {}
        for pk in pkls:
            d = pickle.load(open(pk, 'rb'))
            info.update(d['lib'])
            for k, v in d['data'].items():
                self.cat.setdefault(k, {}).update(v)
        for name, (fam, w, core, p, dd) in info.items():
            for nm in {name, canon_name(name), fixes.get(name, name)}:
                if nm not in st.LIB:
                    st.LIB[nm] = st.GType(nm, core, p, dd, fam, w)
        self.types = {x for x, y in self.cat} | {y for x, y in self.cat}
        self.fixes = fixes
        # True periods: a registered type whose core repeats sooner than its
        # family period (Bbar repeats every (4, -2), not (12, -6)) has
        # several representatives v of one physical glider.  Classes stay
        # keyed by the registered lattice (that is how the catalogue was
        # built, and every representative's class is in it); world lines
        # are canonicalised by the true period so equal gliders compare
        # equal.
        self.true = {}
        for n in self.types:
            g = st.LIB[n]
            k0 = (g.phase[0][0], g.phase[0][1])
            js = [j for j in range(1, g.p) if (g.phase[j][0], g.phase[j][1]) == k0 and (g.d * j) % g.p == 0]
            self.true[n] = (js[0], g.d * js[0] // g.p) if js else (g.p, g.d)

    def name(self, n):
        n = self.fixes.get(n, n)
        c = canon_name(n)
        return c if c in self.types else n

    @staticmethod
    def per(n):
        g = st.LIB[n]
        return g.p, g.d

    @staticmethod
    def vel(n):
        g = st.LIB[n]
        return Fraction(g.d, g.p)

    def canon(self, n, v):
        p, d = self.true.get(n) or self.per(n)
        k = v[0] // p
        return (v[0] - k * p, v[1] - k * d)

    def approaching(self, x, y):
        return self.vel(x) > self.vel(y)

    def klass(self, x, vx, y, vy):
        return st.klass(x, vx, y, vy)

    def fire(self, x, vx, y, vy):
        """Products of the collision of adjacent (x, vx) left of (y, vy), with
        world lines, or None if the pair or class is uncatalogued, unsettled,
        or gives a product outside the model."""
        tab = self.cat.get((x, y))
        if tab is None:
            return None
        c = self.klass(x, vx, y, vy)
        if c not in tab:
            return None
        v1, v2, out, ok = tab[c]
        if not ok:
            return None
        # (vx, vy) = (v1 + tau + a Px, v2 + tau + b Py) for some a, b.
        (px, dx), (py, dy) = self.per(x), self.per(y)
        D = (vy[0] - vx[0] - (v2[0] - v1[0]), vy[1] - vx[1] - (v2[1] - v1[1]))
        det = px * dy - dx * py
        an = D[0] * dy - D[1] * py
        bn = px * D[1] - dx * D[0]
        assert an % det == 0 and bn % det == 0, (x, y, vx, vy, c)
        a = an // det
        tau = (vx[0] - v1[0] + a * px, vx[1] - v1[1] + a * dx)
        prods = []
        for n, v in out:
            nm = self.name(n)
            if nm not in self.types and nm != 'W':
                return None
            prods.append((nm, self.canon(nm, (v[0] + tau[0], v[1] + tau[1]))))
        return prods

    def succ(self, word):
        """(i, successor) for every adjacent approaching pair that fires
        inside the model; pairs that leave it are reported as (i, None)."""
        for i in range(len(word) - 1):
            (x, vx), (y, vy) = word[i], word[i + 1]
            if not self.approaching(x, y):
                continue
            p = self.fire(x, vx, y, vy)
            yield i, (None if p is None else word[:i] + tuple(p) + word[i + 2:])


def pos(n, v, t):
    """Approximate x of instance (n, v) at time t (its world line)."""
    g = st.LIB[n]
    return v[1] + (t - v[0]) * g.d / g.p


def shape(word):
    """A word up to common translation: types and relative world lines,
    each relative vector reduced mod the pair lattice of neighbours."""
    if not word:
        return ()
    n0, v0 = word[0]
    out = [n0]
    for (a, va), (b, vb) in zip(word, word[1:]):
        out.append((b, st.klass(a, va, b, vb)))
    return tuple(out)
