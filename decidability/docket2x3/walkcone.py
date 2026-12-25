"""The right vectors behind a walk, class by class, as points of simplicial cones.

Behind a walk the right half-tape carries a vector J = (1; y; x): y is the
count vector of its cells as the next sweep will leave them, x that of the
cells as the walk found them. A cell written in front acts on J by a matrix
over the naturals. Given a right automaton whose states classify the
half-tapes a walk leaves, `build` finds for each state the smallest vector of
the class (its base) and the extreme rays of the cone of nonnegative vectors
in the span of the class's differences. When each cone is simplicial, every
vector of the class is base + sum c_i ray_i with c in the naturals, no two
ways, and a cell in front acts on (1, c) by a matrix over the naturals: these
are the right matrices of a count level in which no vector is written twice.

The classes are sampled to a depth, so what comes out is a proposal; the
certificate built from it is what gets checked.
"""
import itertools
from fractions import Fraction
from math import gcd

import numpy as np
import sympy


def primitive(v):
    v = [Fraction(int(x.p), int(x.q)) if hasattr(x, 'p') else Fraction(x) for x in v]
    den = 1
    for x in v:
        den = den * x.denominator // gcd(den, x.denominator)
    w = [int(x * den) for x in v]
    g = 0
    for x in w:
        g = gcd(g, abs(x))
    return [x // g for x in w] if g else w


def cone_rays(D):
    """Extreme rays of {v in rowspace(D) : v >= 0}, as primitive integer vectors."""
    B = [list(r) for r in sympy.Matrix(D.tolist()).rref()[0].tolist() if any(r)]
    k = len(B)
    if k == 0:
        return []
    Bm = sympy.Matrix(B)
    if k == 1:
        v = primitive(B[0])
        v = v if sum(v) > 0 else [-x for x in v]
        return [v] if min(v) >= 0 else []
    cols = {}
    for j in range(Bm.shape[1]):
        c = primitive([Bm[i, j] for i in range(k)])
        if any(c):
            cols.setdefault(tuple(c), j)
    out = []
    # A ray is where k - 1 independent coordinates vanish.
    for sub in itertools.combinations(list(cols.values()), k - 1):
        ns = Bm[:, list(sub)].T.nullspace()
        if len(ns) != 1:
            continue
        v = primitive(list(ns[0].T * Bm))
        if sum(v) < 0:
            v = [-x for x in v]
        if min(v) >= 0 and any(v) and v not in out:
            out.append(v)
    return out


def solve(gens, v):
    """Coordinates of `v` over the independent vectors `gens`, or None."""
    try:
        sol = sympy.Matrix(gens).T.gauss_jordan_solve(sympy.Matrix(v))[0]
    except ValueError:
        return None
    if sol.free_symbols:
        return None
    return [Fraction(int(x.p), int(x.q)) for x in sol]


def build(dr, start, step, depth):
    """`dr[b][t]`: the right automaton. `start = (state, J)`: the half-tape a
    turn leaves. `step(b, t)`: the matrix on J when a walk writes `t` in front
    of a half-tape of class `b`, or None when no walk does that.

    Returns `shape[b]` (the base and the rays of class `b`) and `AR[(b, t)]`,
    whose entry `[i][j]` is the coefficient of generator `j` of class
    `dr[b][t]` in the image of generator `i` of class `b`.
    """
    natural = lambda c: c is not None and all(x >= 0 and x.denominator == 1 for x in c)
    samples = {start[0]: [start[1]]}
    frontier = [start]
    for _ in range(depth):
        nxt = []
        for b, J in frontier:
            for t in range(len(dr[b])):
                P = step(b, t)
                if P is None:
                    continue
                J2, b2 = P @ J, dr[b][t]
                seen = samples.setdefault(b2, [])
                if not any((J2 == K).all() for K in seen):
                    seen.append(J2)
                    nxt.append((b2, J2))
        frontier = nxt
    shape = {}
    for b, v in samples.items():
        M = np.array(v, dtype=object)
        base = M.min(axis=0)
        D = M - base
        rank = sympy.Matrix(D.tolist()).rank()
        rays = cone_rays(D) if rank else []
        assert len(rays) == rank, f'class {b}: {len(rays)} rays in dimension {rank}'
        gens = [list(base)] + rays
        for J in v:
            c = solve(gens, list(J))
            assert natural(c) and c[0] == 1, f'class {b}: a vector outside the cone'
        shape[b] = gens
    AR = {}
    for b, gens in shape.items():
        for t in range(len(dr[b])):
            P = step(b, t)
            if P is None:
                continue
            target = shape[dr[b][t]]
            rows = []
            for g in gens:
                c = solve(target, list(P @ np.array(g, dtype=object)))
                assert natural(c), f'class {b}, cell {t}: not over the naturals'
                rows.append([int(x) for x in c])
            AR[(b, t)] = rows
    return shape, AR
