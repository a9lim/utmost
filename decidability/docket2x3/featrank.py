"""Ranks over hand-made features, by linear programming.

A level of a rank is a weighted automaton: a row vector carried along the
left half-tape by matrices `AL[a, x]`, a column vector along the right
half-tape by `AR[b, x]`, and a matrix `W` per class. When the two families
`AL` and `AR` are fixed (the *features*: what a level may count), the
conditions on the `W` are linear, so a level is one linear programme: weak on
every live class transition, strict on as many as possible. This module holds
the pieces: side automata, the greatest closed set over them, the class
transitions as `src/rank.rs` lists them, the programme, and the certificate
line in the format of `utmost rank --certs`.

The machine-specific features are in `quadratic.py`.
"""
import itertools

import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

from tm import parse


class Cert:
    """Two side automata (`dl[a][x]`, `dr[b][x]`, state 0 first and fixed by a
    blank) and the greatest closed set over them."""

    def __init__(self, spec, dl, dr):
        self.spec, self.t = spec, parse(spec)
        self.m, self.n = len(self.t), len(self.t[0])
        self.dl, self.dr = dl, dr
        self.kl, self.kr = len(dl), len(dr)
        assert dl[0][0] == 0 and dr[0][0] == 0
        self.nonhalt = self.greatest_closed()

    def cls(self, a, q, s, b):
        return ((a * self.m + q) * self.n + s) * self.kr + b

    def uncls(self, c):
        b = c % self.kr
        s = (c // self.kr) % self.n
        q = (c // self.kr // self.n) % self.m
        a = c // self.kr // self.n // self.m
        return a, q, s, b

    def successors(self, a, q, s, b):
        """Classes one step after a configuration of class (a, q, s, b), with
        the matrices the step names: (right?, dst, near, far)."""
        act = self.t[q][s]
        if act is None:
            return None
        w, d, q2 = act
        out = []
        if d == "R":
            a2 = self.dl[a][w]
            for b2 in range(self.kr):
                for x in range(self.n):
                    if self.dr[b2][x] == b:
                        out.append((True, self.cls(a2, q2, x, b2), a * self.n + w, b2 * self.n + x))
        else:
            b2 = self.dr[b][w]
            for a2 in range(self.kl):
                for x in range(self.n):
                    if self.dl[a2][x] == a:
                        out.append((False, self.cls(a2, q2, x, b2), b * self.n + w, a2 * self.n + x))
        return out

    def greatest_closed(self):
        total = self.kl * self.m * self.n * self.kr
        marked = [True] * total
        succ = []
        for c in range(total):
            s = self.successors(*self.uncls(c))
            succ.append(s)
            if s is None:
                marked[c] = False
        changed = True
        while changed:
            changed = False
            for c in range(total):
                if marked[c] and any(not marked[d] for _, d, _, _ in succ[c]):
                    marked[c] = False
                    changed = True
        return marked

    def transitions(self):
        """Class transitions between unmarked classes: (right?, src, dst, near, far)."""
        out = []
        for c in range(len(self.nonhalt)):
            if self.nonhalt[c]:
                continue
            s = self.successors(*self.uncls(c))
            for right, d, near, far in s or []:
                if not self.nonhalt[d]:
                    out.append((right, c, d, near, far))
        return out


class Features:
    """`d`, and integer matrices `al[(a, x)]`, `ar[(b, x)]` (numpy, d x d).
    Coordinate 0 of both vectors is the constant 1."""

    def __init__(self, name, d, al, ar, lsup=None, rsup=None):
        self.name, self.d, self.al, self.ar = name, d, al, ar
        # coordinates a W may use on each side (others stay zero)
        self.lsup = list(range(d)) if lsup is None else lsup
        self.rsup = list(range(d)) if rsup is None else rsup


def solve_level(cert, feat, live, want=None, integer=True, wmax=None):
    """One level over `feat`: weak on `live`, strict on as many as it can
    (or on at least the transitions `want` selects). Returns (W, strict) with
    W[class] a d x d integer matrix, or None."""
    d = feat.d
    classes = sorted({t[1] for t in live} | {t[2] for t in live})
    index = {}
    for c in classes:
        for i in feat.lsup:
            for j in feat.rsup:
                index[(c, i, j)] = len(index)
    nw = len(index)
    nt = len(live)
    rows = []
    A = lil_matrix((nt * d * d, nw + nt))
    r = 0
    for ti, (right, src, dst, near, far) in enumerate(live):
        # X - Y >= 0 entrywise, X00 - Y00 >= delta
        if right:
            ar, al = feat.ar[far], feat.al[near]
            # X = W[src] @ ar ; Y = al @ W[dst]
            for i in range(d):
                for j in range(d):
                    used = False
                    for k in feat.rsup:
                        if ar[k, j] and i in feat.lsup:
                            A[r, index[(src, i, k)]] += ar[k, j]
                            used = True
                    for k in feat.lsup:
                        if al[i, k] and j in feat.rsup:
                            A[r, index[(dst, k, j)]] -= al[i, k]
                            used = True
                    if i == 0 and j == 0:
                        A[r, nw + ti] = -1
                        used = True
                    if used:
                        r += 1
        else:
            al, ar = feat.al[far], feat.ar[near]
            # X = al @ W[src] ; Y = W[dst] @ ar
            for i in range(d):
                for j in range(d):
                    used = False
                    for k in feat.lsup:
                        if al[i, k] and j in feat.rsup:
                            A[r, index[(src, k, j)]] += al[i, k]
                            used = True
                    for k in feat.rsup:
                        if ar[k, j] and i in feat.lsup:
                            A[r, index[(dst, i, k)]] -= ar[k, j]
                            used = True
                    if i == 0 and j == 0:
                        A[r, nw + ti] = -1
                        used = True
                    if used:
                        r += 1
    A = A.tocsr()[:r]
    cost = np.zeros(nw + nt)
    cost[nw:] = -1
    cost[:nw] = 1e-4  # prefer small weights
    lo = np.zeros(nw + nt)
    hi = np.concatenate([np.full(nw, np.inf if wmax is None else wmax), np.ones(nt)])
    if want is not None:
        for ti, t in enumerate(live):
            if want(t):
                lo[nw + ti] = 1
    if integer:
        res = milp(cost, constraints=LinearConstraint(A, 0, np.inf), integrality=np.ones(nw + nt),
                   bounds=Bounds(lo, hi), options={"time_limit": 60})
        if res.x is None:
            return None
        x = np.rint(res.x).astype(int)
    else:
        res = linprog(cost, A_ub=-A, b_ub=np.zeros(r), bounds=list(zip(lo, hi)), method="highs")
        if res.status != 0:
            return None
        x = res.x
    W = {}
    for (c, i, j), v in index.items():
        if x[v]:
            W.setdefault(c, np.zeros((d, d), dtype=object))[i, j] = x[v]
    strict = [ti for ti in range(nt) if x[nw + ti] > 0.5]
    return W, strict


def fall(cert, feat, W, t):
    """'fails', 'weak' or 'strict', as `Level::fall`."""
    d = feat.d
    zero = np.zeros((d, d), dtype=object)
    right, src, dst, near, far = t
    ws, wd = W.get(src, zero), W.get(dst, zero)
    if right:
        X, Y = ws.dot(feat.ar[far]), feat.al[near].dot(wd)
    else:
        X, Y = feat.al[far].dot(ws), wd.dot(feat.ar[near])
    if (X < Y).any():
        return "fails"
    return "strict" if X[0, 0] > Y[0, 0] else "weak"


def packed_hex(fields, bits):
    v = 0
    for i, f in enumerate(fields):
        assert 0 <= f < (1 << bits)
        v |= int(f) << (i * bits)
    return hex(v)


def level_text(cert, feat, W):
    d = feat.d
    n, m = cert.n, cert.m
    l0 = [1] + [0] * (d - 1)
    r0 = [1] + [0] * (d - 1)
    al = [int(feat.al[a * n + x][i, j]) for a in range(cert.kl) for x in range(n) for i in range(d) for j in range(d)]
    ar = [int(feat.ar[b * n + x][i, j]) for b in range(cert.kr) for x in range(n) for i in range(d) for j in range(d)]
    zero = np.zeros((d, d), dtype=object)
    w = [int(W.get(c, zero)[i, j]) for c in range(len(cert.nonhalt)) for i in range(d) for j in range(d)]
    top = max(l0 + r0 + al + ar + w)
    bits = max(1, int(top).bit_length())
    return f"{d}:{bits}:" + ":".join(packed_hex(v, bits) for v in (l0, r0, al, ar, w))


def cert_line(cert, levels):
    """The certificate as one line of a `--certs` file."""
    flat = lambda t: ",".join(str(x) for row in t for x in row)
    marked = packed_hex([1 if b else 0 for b in cert.nonhalt], 1)
    return "\t".join([cert.spec, str(cert.kl), str(cert.kr), flat(cert.dl), flat(cert.dr), marked,
                      ";".join(level_text(cert, f, W) for f, W in levels)])


def weight(cert, levels):
    """The size the class table counts: unmarked classes x 3 x (1 + sum d^2)."""
    return sum(1 for b in cert.nonhalt if not b) * 3 * (1 + sum(f.d ** 2 for f, _ in levels))
