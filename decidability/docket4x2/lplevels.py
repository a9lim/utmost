#!/usr/bin/env python3
"""Rank levels by linear programming over fixed feature automata (4x2-guess.md).

    lplevels.py PARTIAL [OUT] [--feats SPEC]

PARTIAL is a line (or file of lines) that `utmost rank` writes with UTMOST_RANK_PARTIAL=FILE: a
closed set, its side automata and the levels the SAT search found, complete or not, in the
format of `--certs`. The levels the search found are kept; this adds levels until no class
transition is left or none can be found.

A level of `Utmost/Rank.lean` is a weighted automaton on each side riding on the side automata,
and a matrix `W` per class joining them. The SAT search chooses all of it, at dimension up to 4
and entries up to 2. Here the side weighted automata are fixed in advance, a direct sum of
features of the half-tape read from its far end (a constant, `seen`, the extent, counts of
symbols and of side-automaton states, moments, runs since an event); then every inequality of
`Rank.check` is linear in the `W`s, and the level weak on every live transition and strict on as
many as possible is one linear program. The solution is made integral by solving again with the
strict set fixed and scaling, and is checked exactly here and again by `utmost rank --certs`.

A level's left and right vectors live in separate spaces, so left features and right features
share coordinate indices: the dimension is one more than the larger feature count.
"""
import sys
import itertools
from fractions import Fraction
from math import lcm

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog, milp, LinearConstraint, Bounds


# ---------------------------------------------------------------- certificates

def parse_spec(spec):
    rows = spec.split('_')
    m, n = len(rows), len(rows[0]) // 3
    T = {}
    for q, row in enumerate(rows):
        for s in range(n):
            c = row[3 * s:3 * s + 3]
            T[(q, s)] = None if c[0] == '-' or c[2] == 'Z' else (int(c[0]), c[1] == 'R', ord(c[2]) - 65)
    return m, n, T


def unpack_hex(text, bits, count):
    v = int(text, 16)
    mask = (1 << bits) - 1
    return [(v >> (i * bits)) & mask for i in range(count)]


def pack_hex(fields, bits):
    v = 0
    for i, f in enumerate(fields):
        assert 0 <= f < (1 << bits), (f, bits)
        v |= int(f) << (i * bits)
    return hex(v)


class Cert:
    def __init__(self, line):
        f = line.rstrip('\n').split('\t')
        self.spec = f[0]
        self.m, self.n, self.T = parse_spec(self.spec)
        self.kl, self.kr = int(f[1]), int(f[2])
        self.dl = [int(x) for x in f[3].split(',')]
        self.dr = [int(x) for x in f[4].split(',')]
        m, n = self.m, self.n
        self.ncls = self.kl * m * n * self.kr
        v = int(f[5], 16)
        self.nonhalt = [(v >> i) & 1 == 1 for i in range(self.ncls)]
        self.levels = []
        for text in f[6].split(';') if len(f) > 6 else []:
            if not text:
                continue
            d, bits, l0, r0, al, ar, w = text.split(':')
            d, bits = int(d), int(bits)
            self.levels.append(dict(
                d=d, l0=unpack_hex(l0, bits, d), r0=unpack_hex(r0, bits, d),
                al=unpack_hex(al, bits, self.kl * n * d * d),
                ar=unpack_hex(ar, bits, self.kr * n * d * d),
                w=unpack_hex(w, bits, self.ncls * d * d)))

    def cls(self, a, q, s, b):
        return ((a * self.m + q) * self.n + s) * self.kr + b

    def decode(self, c):
        b = c % self.kr
        s = (c // self.kr) % self.n
        q = (c // self.kr // self.n) % self.m
        a = c // self.kr // self.n // self.m
        return a, q, s, b

    def transitions(self):
        """As `rank::transitions`: (right, src, dst, near, far)."""
        m, n, kl, kr = self.m, self.n, self.kl, self.kr
        out = []
        for q in range(m):
            for s in range(n):
                act = self.T[(q, s)]
                if act is None:
                    continue
                w, right, q2 = act
                if right:
                    for a in range(kl):
                        a2 = self.dl[a * n + w]
                        for b2 in range(kr):
                            for x in range(n):
                                b = self.dr[b2 * n + x]
                                src, dst = self.cls(a, q, s, b), self.cls(a2, q2, x, b2)
                                if not self.nonhalt[src] and not self.nonhalt[dst]:
                                    out.append((True, src, dst, a * n + w, b2 * n + x))
                else:
                    for a2 in range(kl):
                        for x in range(n):
                            a = self.dl[a2 * n + x]
                            for b in range(kr):
                                b2 = self.dr[b * n + w]
                                src, dst = self.cls(a, q, s, b), self.cls(a2, q2, x, b2)
                                if not self.nonhalt[src] and not self.nonhalt[dst]:
                                    out.append((False, src, dst, b * n + w, a2 * n + x))
        return out

    def line(self):
        hexbits = 0
        for i, b in enumerate(self.nonhalt):
            if b:
                hexbits |= 1 << i
        parts = [self.spec, str(self.kl), str(self.kr), ','.join(map(str, self.dl)),
                 ','.join(map(str, self.dr)), hex(hexbits)]
        lv = []
        for L in self.levels:
            mx = max(max(L['l0']), max(L['r0']), max(L['al']), max(L['ar']), max(L['w']), 1)
            bits = max(1, int(mx).bit_length())
            lv.append('%d:%d:%s:%s:%s:%s:%s' % (L['d'], bits, pack_hex(L['l0'], bits), pack_hex(L['r0'], bits),
                                                pack_hex(L['al'], bits), pack_hex(L['ar'], bits),
                                                pack_hex(L['w'], bits)))
        parts.append(';'.join(lv))
        return '\t'.join(parts)


def mat(L, table, idx):
    d = L['d']
    return np.array(L[table][idx * d * d:(idx + 1) * d * d], dtype=object).reshape(d, d)


def fall(L, t):
    """'S' strict, 'W' weak, 'F' fails, exactly."""
    right, src, dst, near, far = t
    if right:
        X = mat(L, 'w', src).dot(mat(L, 'ar', far))
        Y = mat(L, 'al', near).dot(mat(L, 'w', dst))
    else:
        X = mat(L, 'al', far).dot(mat(L, 'w', src))
        Y = mat(L, 'w', dst).dot(mat(L, 'ar', near))
    if (X < Y).any():
        return 'F'
    return 'S' if X[0, 0] > Y[0, 0] else 'W'


def well_formed(c, L):
    d, n = L['d'], c.n
    if not (d > 0 and L['l0'][0] > 0 and L['r0'][0] > 0):
        return False
    for a in range(c.kl):
        for x in range(n):
            if mat(L, 'al', a * n + x)[0, 0] <= 0:
                return False
    for b in range(c.kr):
        for x in range(n):
            if mat(L, 'ar', b * n + x)[0, 0] <= 0:
                return False
    l0 = np.array(L['l0'], dtype=object)
    r0 = np.array(L['r0'], dtype=object)
    return (l0.dot(mat(L, 'al', 0)) == l0).all() and (mat(L, 'ar', 0).dot(r0) == r0).all()


def check(c, trans):
    """The whole list good on every transition (Rank.check)."""
    for L in c.levels:
        if not well_formed(c, L):
            return False
    for t in trans:
        ok = False
        for L in c.levels:
            f = fall(L, t)
            if f == 'F':
                break
            if f == 'S':
                ok = True
                break
        if not ok:
            return False
    return True


# ---------------------------------------------------------------- features

class Feats:
    """A weighted automaton on one side: `coef[(a, x)]` is a matrix C with new_f = sum_g C[f][g]
    old_g, coordinate 0 the constant. Built from named features."""

    def __init__(self, k, n, d_side):
        self.k, self.n, self.d = k, n, d_side  # d_side: side automaton transitions d[a*n+x]
        self.names = ['1']
        self.rules = []  # functions (a, x, a2, idx) -> dict new_f -> {g: coef}

    def add(self, name, rule):
        """rule(a, x, a2, idx) -> {g_index: coef} for this feature's new value; idx maps names."""
        self.names.append(name)
        self.rules.append(rule)

    def matrices(self):
        D = len(self.names)
        idx = {nm: i for i, nm in enumerate(self.names)}
        out = {}
        for a in range(self.k):
            for x in range(self.n):
                a2 = self.d[a * self.n + x]
                C = np.zeros((D, D), dtype=object)
                C[0, 0] = 1
                for f, rule in enumerate(self.rules, start=1):
                    for g, v in rule(a, x, a2, idx).items():
                        C[f, g] += v
                out[(a, x)] = C
        # blank invariance on the blank vector e0: column 0 of C at (0, 0) is e0
        C = out[(0, 0)]
        assert all(C[f, 0] == 0 for f in range(1, D)), 'a feature moves on blanks at the far end'
        return out


def std_feats(k, n, dside, which):
    """A library of features. `which` is a set of tags."""
    F = Feats(k, n, dside)
    # seen and ext: seen' = 1 if x != 0 else seen; ext' = ext + seen'
    F.add('seen', lambda a, x, a2, I: {0: 1} if x else {I['seen']: 1})
    F.add('ext', lambda a, x, a2, I: {I['ext']: 1, 0: 1} if x else {I['ext']: 1, I['seen']: 1})
    if 'ones' in which or 'zeros' in which:
        # blanks between the head and the farthest nonblank
        F.add('cnt0', lambda a, x, a2, I: {I['cnt0']: 1, I['seen']: 1} if x == 0 else {I['cnt0']: 1})
    if 'ones' in which:
        for y in range(1, n):
            F.add('cnt%d' % y, lambda a, x, a2, I, y=y: {I['cnt%d' % y]: 1, 0: 1 if x == y else 0})
    if 'states' in which:
        for t in range(k):
            def r(a, x, a2, I, t=t):
                inc = 1 if (a2 == t and not (a == 0 and x == 0)) else 0
                return {I['st%d' % t]: 1, 0: inc}
            F.add('st%d' % t, r)
    if 'events' in which:
        for (e_a, e_x) in itertools.product(range(k), range(n)):
            if (e_a, e_x) == (0, 0):
                continue
            def r(a, x, a2, I, e_a=e_a, e_x=e_x):
                return {I['ev%d_%d' % (e_a, e_x)]: 1, 0: 1 if (a, x) == (e_a, e_x) else 0}
            F.add('ev%d_%d' % (e_a, e_x), r)
    if 'moments' in which:
        # mom1' = mom1 + cnt1' (each cell's distance from the near end grows by one)
        if 'cnt1' not in F.names:
            F.add('cnt1', lambda a, x, a2, I: {I['cnt1']: 1, 0: 1 if x == 1 else 0})
        F.add('mom1', lambda a, x, a2, I: {I['mom1']: 1, I['cnt1']: 1, 0: 1 if x == 1 else 0})
        # moment of the extent: sum of distances of the cells up to the last nonblank
        F.add('momext', lambda a, x, a2, I: {I['momext']: 1, I['ext']: 1, 0: 1} if x
              else {I['momext']: 1, I['ext']: 1, I['seen']: 1})
    if 'pairs' in which or 'triples' in which:
        # The weighted automaton's own memory: indicators of the last symbol read (the nearest
        # cell once the half-tape is read), a blank counted only inside the support, and counts
        # of each pair of neighbours.
        def lastrule(y):
            def r(a, x, a2, I):
                if x != y:
                    return {}
                return {0: 1} if y else {I['seen']: 1}
            return r
        for y in range(n):
            F.add('last%d' % y, lastrule(y))
        for y in range(n):
            for z in range(n):
                F.add('pr%d%d' % (y, z), lambda a, x, a2, I, y=y, z=z:
                      {I['pr%d%d' % (y, z)]: 1, I['last%d' % y]: 1} if x == z else {I['pr%d%d' % (y, z)]: 1})
    if 'triples' in which:
        for y in range(n):
            for z in range(n):
                F.add('l2%d%d' % (y, z), lambda a, x, a2, I, y=y, z=z:
                      {I['last%d' % y]: 1} if x == z else {})
        for y, z, u in itertools.product(range(n), repeat=3):
            F.add('tr%d%d%d' % (y, z, u), lambda a, x, a2, I, y=y, z=z, u=u:
                  {I['tr%d%d%d' % (y, z, u)]: 1, I['l2%d%d' % (y, z)]: 1} if x == u
                  else {I['tr%d%d%d' % (y, z, u)]: 1})
    if 'marks' in which:
        # pos_y: the extent (cells from the far end, counted from the first nonblank) at the last
        # cell holding y, so the cells up to the y nearest the head; a run of other symbols next
        # to the head is not counted. prev_y: pos_y before the last cell was read, prev2_y before
        # the last two.
        for y in range(n):
            def r(a, x, a2, I, y=y):
                if x != y:
                    return {I['pos%d' % y]: 1}
                return {I['ext']: 1, 0: 1} if x else {I['ext']: 1, I['seen']: 1}
            F.add('pos%d' % y, r)
        for y in range(n):
            F.add('prev%d' % y, lambda a, x, a2, I, y=y: {I['pos%d' % y]: 1})
        for y in range(n):
            F.add('prevv%d' % y, lambda a, x, a2, I, y=y: {I['prev%d' % y]: 1})
    if 'part' in which:
        # The support cut at the y nearest the head: upto_y the cells up to and including it,
        # after_y the cells after it, so that upto_y + after_y is the extent and every count is a
        # sum over disjoint cells (Rank.check compares coefficients, so the inequality
        # upto_y <= extent has to be in the basis, not proved). Reading y moves after_y into upto_y.
        for y in range(n):
            def ru(a, x, a2, I, y=y):
                if x != y:
                    return {I['upto%d' % y]: 1}
                if x:
                    return {I['upto%d' % y]: 1, I['after%d' % y]: 1, 0: 1}
                return {I['upto%d' % y]: 1, I['after%d' % y]: 1, I['seen']: 1}
            def ra(a, x, a2, I, y=y):
                if x == y:
                    return {}
                return {I['after%d' % y]: 1, 0: 1} if x else {I['after%d' % y]: 1, I['seen']: 1}
            F.add('upto%d' % y, ru)
            F.add('after%d' % y, ra)
    if 'part2' in which:
        # The support cut at the two y's nearest the head: twoU_y up to the second, twoM_y from
        # there to the nearest, twoT_y after it (a sum of the three is the extent).
        for y in range(n):
            def rU(a, x, a2, I, y=y):
                if x != y:
                    return {I['twoU%d' % y]: 1}
                return {I['twoU%d' % y]: 1, I['twoM%d' % y]: 1}
            def rM(a, x, a2, I, y=y):
                if x != y:
                    return {I['twoM%d' % y]: 1}
                return {I['twoT%d' % y]: 1, 0: 1} if x else {I['twoT%d' % y]: 1, I['seen']: 1}
            def rT(a, x, a2, I, y=y):
                if x == y:
                    return {}
                return {I['twoT%d' % y]: 1, 0: 1} if x else {I['twoT%d' % y]: 1, I['seen']: 1}
            F.add('twoU%d' % y, rU)
            F.add('twoM%d' % y, rM)
            F.add('twoT%d' % y, rT)
    if 'ppairs' in which:
        # pairs of neighbours by the parity of their distance from the near end: each cell read
        # swaps the two counts (a permutation, which only a weighted automaton can do for
        # unboundedly many pairs), and the new pair enters at distance 0. Needs 'pairs'.
        for y in range(n):
            for z in range(n):
                def ev(a, x, a2, I, y=y, z=z):
                    out = {I['od%d%d' % (y, z)]: 1}
                    if x == z:
                        out[I['last%d' % y]] = 1
                    return out
                F.add('ev%d%d' % (y, z), ev)
                F.add('od%d%d' % (y, z), lambda a, x, a2, I, y=y, z=z: {I['ev%d%d' % (y, z)]: 1})
    if 'runs' in which:
        # for each side state t: cells read since the side automaton was last in state t
        # (gated by seen so that blanks at the far end count nothing)
        for t in range(k):
            def r(a, x, a2, I, t=t):
                if a2 == t:
                    return {}
                return {I['run%d' % t]: 1, 0: 1} if x else {I['run%d' % t]: 1, I['seen']: 1}
            F.add('run%d' % t, r)
    return F


# ---------------------------------------------------------------- the LP

def build_level(c, live, FL, FR, strict_only=None, integral=False, bound=None, verbose=False):
    """A level over fixed features FL, FR (Feats) weak on every live transition, strict on as many
    as possible. Returns (level dict, list of strict transitions) or None."""
    n = c.n
    AL = FL.matrices()
    AR = FR.matrices()
    dl, dr = len(FL.names), len(FR.names)
    # left vector row: new_j = sum_i old_i aL[i][j], aL = C^T (C[f][g]: new_f from old_g)
    aL = {k: v.T for k, v in AL.items()}
    aR = AR  # right column: new_i = sum_j aR[i][j] old_j, aR = C
    classes = sorted({t[1] for t in live} | {t[2] for t in live})
    cix = {cl: i for i, cl in enumerate(classes)}
    nv_w = len(classes) * dl * dr

    def wvar(cl, i, j):
        return (cix[cl] * dl + i) * dr + j

    rows, cols, vals = [], [], []
    rhs_lo = []
    nrow = 0
    strict_vars = []
    tlist = list(live)
    # constraint X - Y >= 0 entrywise; strictness: X00 - Y00 - s_t >= 0
    for ti, t in enumerate(tlist):
        right, src, dst, near, far = t
        a_near_l = c.decode(src)
        # matrices of the side automaton steps
        if right:
            # X = W_src . aR[far], Y = aL[near] . W_dst
            b2, x = divmod(far, n)
            a, w = divmod(near, n)
            P = aR[(b2, x)]  # dr x dr
            Q = aL[(a, w)]  # dl x dl
            for i in range(dl):
                for j in range(dr):
                    coefs = {}
                    for k in range(dr):
                        if P[k, j]:
                            v = wvar(src, i, k)
                            coefs[v] = coefs.get(v, 0) + P[k, j]
                    for k in range(dl):
                        if Q[i, k]:
                            v = wvar(dst, k, j)
                            coefs[v] = coefs.get(v, 0) - Q[i, k]
                    coefs = {v: cf for v, cf in coefs.items() if cf}
                    if not coefs and not (i == 0 and j == 0):
                        continue
                    for v, cf in coefs.items():
                        rows.append(nrow); cols.append(v); vals.append(float(cf))
                    if i == 0 and j == 0:
                        strict_vars.append((ti, nrow))
                    nrow += 1
        else:
            # X = aL[far] . W_src, Y = W_dst . aR[near]
            a2, x = divmod(far, n)
            b, w = divmod(near, n)
            P = aL[(a2, x)]
            Q = aR[(b, w)]
            for i in range(dl):
                for j in range(dr):
                    coefs = {}
                    for k in range(dl):
                        if P[i, k]:
                            v = wvar(src, k, j)
                            coefs[v] = coefs.get(v, 0) + P[i, k]
                    for k in range(dr):
                        if Q[k, j]:
                            v = wvar(dst, i, k)
                            coefs[v] = coefs.get(v, 0) - Q[k, j]
                    coefs = {v: cf for v, cf in coefs.items() if cf}
                    if not coefs and not (i == 0 and j == 0):
                        continue
                    for v, cf in coefs.items():
                        rows.append(nrow); cols.append(v); vals.append(float(cf))
                    if i == 0 and j == 0:
                        strict_vars.append((ti, nrow))
                    nrow += 1
    ns = len(tlist)
    nvar = nv_w + ns
    # s_t enters the (0,0) row of t with coefficient -1
    for ti, r in strict_vars:
        rows.append(r); cols.append(nv_w + ti); vals.append(-1.0)
    A = sp.csr_matrix((vals, (rows, cols)), shape=(nrow, nvar))
    if strict_only is None:
        cobj = np.zeros(nvar)
        cobj[nv_w:] = -1.0
        lb = np.zeros(nvar)
        ub = np.full(nvar, np.inf)
        ub[nv_w:] = 1.0
        if bound:
            ub[:nv_w] = bound
        res = linprog(cobj, A_ub=-A, b_ub=np.zeros(nrow), bounds=list(zip(lb, ub)), method='highs')
        if res.status != 0:
            if verbose:
                print('LP status', res.status, res.message)
            return None
        s = res.x[nv_w:]
        strict = [ti for ti in range(ns) if s[ti] > 1e-7]
        if verbose:
            print('  LP: %d of %d live can be strict (%d vars, %d rows)' % (len(strict), ns, nvar, nrow))
        if not strict:
            return None
    else:
        strict = strict_only
    # integral solution with the strict set fixed: s_t = 1 on strict, 0 elsewhere; minimise sum W
    lb = np.zeros(nvar)
    ub = np.full(nvar, np.inf)
    sset = set(strict)
    for ti in range(ns):
        v = 1.0 if ti in sset else 0.0
        lb[nv_w + ti] = v
        ub[nv_w + ti] = v
    cobj = np.zeros(nvar)
    cobj[:nv_w] = 1.0
    sol = None
    res = linprog(cobj, A_ub=-A, b_ub=np.zeros(nrow), bounds=list(zip(lb, ub)), method='highs')
    if res.status == 0:
        fr = [Fraction(v).limit_denominator(1000) for v in res.x[:nv_w]]
        den = 1
        for f in fr:
            den = lcm(den, f.denominator)
        sol = [int(f * den) for f in fr]
    lev = make_level(c, FL, FR, aL, aR, classes, cix, dl, dr, sol) if sol else None
    if lev is not None:
        st = [ti for ti, t in enumerate(tlist) if fall(lev, t) == 'S']
        bad = [ti for ti, t in enumerate(tlist) if fall(lev, t) == 'F']
        if not bad and st:
            return lev, [tlist[i] for i in st]
        if verbose:
            print('  rounded LP fails on %d, strict %d; trying MILP' % (len(bad), len(st)))
    integ = np.zeros(nvar)
    integ[:nv_w] = 1
    ub2 = ub.copy()
    ub2[:nv_w] = 10 ** 6
    res = milp(cobj, constraints=LinearConstraint(A, lb=np.zeros(nrow), ub=np.full(nrow, np.inf)),
               bounds=Bounds(lb, ub2), integrality=integ, options={'time_limit': 120})
    if res.x is None:
        return None
    sol = [int(round(v)) for v in res.x[:nv_w]]
    lev = make_level(c, FL, FR, aL, aR, classes, cix, dl, dr, sol)
    st = [t for t in tlist if fall(lev, t) == 'S']
    if any(fall(lev, t) == 'F' for t in tlist) or not st:
        return None
    return lev, st


def make_level(c, FL, FR, aL, aR, classes, cix, dl, dr, sol):
    """Pack into the d x d format of Rank.lean, d = max(dl, dr), dropping unused features."""
    W = np.array(sol, dtype=object).reshape(len(classes), dl, dr)
    d = max(dl, dr)
    n, m, kl, kr = c.n, c.m, c.kl, c.kr
    l0 = [1] + [0] * (d - 1)
    r0 = [1] + [0] * (d - 1)
    al = [0] * (kl * n * d * d)
    ar = [0] * (kr * n * d * d)
    for a in range(kl):
        for x in range(n):
            M = aL[(a, x)]
            base = (a * n + x) * d * d
            for i in range(d):
                for j in range(d):
                    if i < dl and j < dl:
                        al[base + i * d + j] = int(M[i, j])
                    elif i == j:
                        al[base + i * d + j] = 0
    for b in range(kr):
        for x in range(n):
            M = aR[(b, x)]
            base = (b * n + x) * d * d
            for i in range(d):
                for j in range(d):
                    if i < dr and j < dr:
                        ar[base + i * d + j] = int(M[i, j])
    w = [0] * (c.ncls * d * d)
    for cl, ci in cix.items():
        base = cl * d * d
        for i in range(dl):
            for j in range(dr):
                w[base + i * d + j] = int(W[ci, i, j])
    return dict(d=d, l0=l0, r0=r0, al=al, ar=ar, w=w)


def compress(c, L):
    """Drop coordinates that no W reads (and that no read coordinate depends on)."""
    d = L['d']
    n = c.n
    usedL, usedR = {0}, {0}
    for cl in range(c.ncls):
        M = mat(L, 'w', cl)
        for i in range(d):
            for j in range(d):
                if M[i, j]:
                    usedL.add(i); usedR.add(j)
    # close: a used left coordinate j depends on i if aL[i][j] != 0
    changed = True
    while changed:
        changed = False
        for a in range(c.kl):
            for x in range(n):
                M = mat(L, 'al', a * n + x)
                for i in range(d):
                    for j in list(usedL):
                        if M[i, j] and i not in usedL:
                            usedL.add(i); changed = True
        for b in range(c.kr):
            for x in range(n):
                M = mat(L, 'ar', b * n + x)
                for i in list(usedR):
                    for j in range(d):
                        if M[i, j] and j not in usedR:
                            usedR.add(j); changed = True
    li, ri = sorted(usedL), sorted(usedR)
    d2 = max(len(li), len(ri))
    out = dict(d=d2, l0=[1] + [0] * (d2 - 1), r0=[1] + [0] * (d2 - 1))
    al = [0] * (c.kl * n * d2 * d2)
    for a in range(c.kl):
        for x in range(n):
            M = mat(L, 'al', a * n + x)
            base = (a * n + x) * d2 * d2
            for p, i in enumerate(li):
                for q, j in enumerate(li):
                    al[base + p * d2 + q] = int(M[i, j])
            if len(li) < d2:  # pad: keep (0,0) positive only
                pass
    ar = [0] * (c.kr * n * d2 * d2)
    for b in range(c.kr):
        for x in range(n):
            M = mat(L, 'ar', b * n + x)
            base = (b * n + x) * d2 * d2
            for p, i in enumerate(ri):
                for q, j in enumerate(ri):
                    ar[base + p * d2 + q] = int(M[i, j])
    w = [0] * (c.ncls * d2 * d2)
    for cl in range(c.ncls):
        M = mat(L, 'w', cl)
        base = cl * d2 * d2
        for p, i in enumerate(li):
            for q, j in enumerate(ri):
                w[base + p * d2 + q] = int(M[i, j])
    out.update(al=al, ar=ar, w=w)
    return out


def finish(c, which=('ones',), verbose=True, max_levels=60):
    trans = c.transitions()
    live = []
    for t in trans:
        done = False
        for L in c.levels:
            f = fall(L, t)
            assert f != 'F', 'a given level fails on a live transition'
            if f == 'S':
                done = True
                break
        if not done:
            live.append(t)
    if verbose:
        print('%s: %d transitions, %d live after %d given levels' % (c.spec, len(trans), len(live), len(c.levels)))
    FL = std_feats(c.kl, c.n, c.dl, set(which))
    FR = std_feats(c.kr, c.n, c.dr, set(which))
    while live and len(c.levels) < max_levels:
        got = build_level(c, live, FL, FR, verbose=verbose)
        if got is None:
            break
        lev, st = got
        lev = compress(c, lev)
        assert all(fall(lev, t) != 'F' for t in live)
        sset = set(st)
        before = len(live)
        live = [t for t in live if fall(lev, t) != 'S']
        assert len(live) < before
        c.levels.append(lev)
        if verbose:
            print('  level %d: d=%d, max entry %d, strict on %d, %d left' % (
                len(c.levels), lev['d'], max(lev['w']), before - len(live), len(live)))
    return live


def main():
    args = sys.argv[1:]
    which = ['ones']
    if '--feats' in args:
        i = args.index('--feats')
        which = args[i + 1].split(',')
        del args[i:i + 2]
    src = args[0]
    out = args[1] if len(args) > 1 else None
    lines = [l for l in open(src) if l.strip()]
    for line in lines:
        c = Cert(line)
        live = finish(c, which)
        if live:
            print('%s: NO, %d left' % (c.spec, len(live)))
            from collections import Counter
            for t in live[:30]:
                a, q, s, b = c.decode(t[1])
                a2, q2, s2, b2 = c.decode(t[2])
                print('   %s (%d,%s,%d,%d) -> (%d,%s,%d,%d)' % ('R' if t[0] else 'L', a, chr(65 + q), s, b,
                                                             a2, chr(65 + q2), s2, b2))
            continue
        ok = check(c, c.transitions())
        print('%s: RANK, %d levels, check %s' % (c.spec, len(c.levels), ok))
        if out and ok:
            with open(out, 'a') as f:
                f.write(c.line() + '\n')


if __name__ == '__main__':
    main()
