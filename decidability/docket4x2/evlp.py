#!/usr/bin/env python3
"""evlp: ranks for `Utmost/Rank.lean` found by linear programming over fixed
feature automata, in place of the SAT search's small learnt ones.

    evlp.py MACHINE [--dfa COMP,COMP,...] [--cross] [--closed LINE] [--out CERTS]
            [--max-levels K] [-v]

A level of `Rank.lean` is a two-sided weighted automaton: a row vector read off
the left half-tape, a column vector off the right, joined by a matrix `W` per
class. `utmost rank` searches all of it by SAT with dimension at most 4 and
entries at most 2. Here the vectors are fixed instead, and only `W` is
searched, which makes the check linear in the unknowns:

- The side automata are products of small components (`--dfa`, the same for
  both sides, read from the far end towards the head): `nb` blank or not,
  `n1` the nearest cell, `n2` the nearest two, `n3` three, `s11` whether a
  `11` has been read, `s00` whether a `00` has been read after the first 1.
- The vector is `(1, f_1, ..., f_k)`, with features that count the cells read
  in each automaton transition `(a, x)`, and reset counters: the cells read
  since the last transition of a set `S` (each single transition, `x = 1`,
  `x = 0` past the blank, and the walls `x` = nearest cell). Blank cells in
  the blank state count for nothing, so the base vectors are fixed, as
  `Level.wellFormed` asks.
- `W` has a constant, a coefficient for each feature of either side, and with
  `--cross` a coefficient for each pair of a left and a right feature.

`Rank.check` asks every level up to the first strict one to be weak entry by
entry on a transition. Level by level, a linear program finds a `W` weak on
every transition still live and strict (entry `(0, 0)` falls by 1) on as many
as it can: the largest such set, since two solutions add. A second program
with that set fixed minimizes the entries, and the solution is rounded and
checked exactly here; the level keeps only the features it uses. When nothing
more can be strict the search fails and prints the live transitions.

With `--closed LINE` the closed set is the one of a certificate line (the
first six fields of a `--certs` line, levels ignored), and the side automata
are its own times the components; without it the closed set is empty (the
machine is to halt from everywhere). `--out` appends the certificate line,
which `utmost rank 4 2 --certs FILE` reads and checks again in Rust.
(4x2-everywhere.md, section 4.)
"""
import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

M_STATES, N_SYMS = 4, 2


def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(2):
            c = row[3 * s:3 * s + 3]
            T[q, s] = None if (c[0] == '-' or c[2] == 'Z') else (int(c[0]), 1 if c[1] == 'R' else -1, ord(c[2]) - 65)
    return T


# ---- side automata --------------------------------------------------------

COMPONENTS = {
    # name: (start, delta(state, x), nearest(state) or None)
    'nb': (0, lambda s, x: 1 if (s or x) else 0, None),
    'n1': (0, lambda s, x: x, lambda s: s),
    'n2': (0, lambda s, x: ((s & 1) << 1) | x, lambda s: s & 1),
    'n3': (0, lambda s, x: ((s & 3) << 1) | x, lambda s: s & 1),
    # seen 11: 0 no & last 0, 1 no & last 1, 2 yes
    's11': (0, lambda s, x: 2 if s == 2 or (s == 1 and x == 1) else x, None),
    # seen 00 after a 1: 0 blank, 1 last 1, 2 last 0 (after a 1), 3 yes
    's00': (0, lambda s, x: 3 if s == 3 or (s == 2 and x == 0) else (1 if x == 1 else (2 if s else 0)), None),
}


# Lookahead automata: run from a counted cell over the cells nearer the head
# (read after it). name: (states, start, delta(state, x)).
LOOKS = {
    'one': (1, 0, lambda b, x: 0),
    'mark1': (2, 0, lambda b, x: 1 if (b or x == 1) else 0),
    'mark0': (2, 0, lambda b, x: 1 if (b or x == 0) else 0),
    # distance to the head, capped: 0, 1, 2, 3+
    'dist': (4, 0, lambda b, x: min(b + 1, 3)),
    # a wall (two equal neighbours) since: 0 none yet & last was the cell's own
    # value 0, 1 none & last 1, 2 seen. The start depends on the cell, see look_start.
    'wall': (3, None, lambda b, x: 2 if b == 2 or b == x else x),
}


def look_start(name, x):
    st = LOOKS[name][1]
    return x if st is None else st


def product(comps, base=None):
    """The reachable product automaton: states as tuples, delta table, start 0.

    `base` is a closed set's own side automaton (a list delta[a*n + x]),
    taken as one more component."""
    parts = [COMPONENTS[c] for c in comps]
    start = tuple(p[0] for p in parts) + ((0,) if base is not None else ())
    states = [start]
    index = {start: 0}
    delta = []
    i = 0
    while i < len(states):
        st = states[i]
        for x in range(N_SYMS):
            nxt = tuple(p[1](s, x) for p, s in zip(parts, st))
            if base is not None:
                nxt = nxt + (base[st[-1] * N_SYMS + x],)
            if nxt not in index:
                index[nxt] = len(states)
                states.append(nxt)
            delta.append(index[nxt])
        i += 1
    assert delta[0] == 0, 'blank must fix the start state'
    nearest = None
    for k, c in enumerate(comps):
        if COMPONENTS[c][2] is not None:
            f = COMPONENTS[c][2]
            nearest = (lambda st, k=k, f=f: f(st[k]))
            break
    return states, delta, nearest


# ---- features --------------------------------------------------------------

def features(k, delta, states, nearest):
    """Feature list for one side: each ('count', set) or ('reset', S, counted).

    A count feature adds 1 for each cell read in a transition of its set; a
    reset counter is set to 0 by a transition of S and adds 1 for the others
    it counts. (0, 0), a blank read in the blank state, is in no set."""
    pairs = [(a, x) for a in range(k) for x in range(N_SYMS) if (a, x) != (0, 0)]
    out = []
    for p in pairs:
        out.append(('count', frozenset([p])))
    sets = []
    for p in pairs:
        sets.append(frozenset([p]))
    sets.append(frozenset(p for p in pairs if p[1] == 1))
    sets.append(frozenset(p for p in pairs if p[1] == 0))
    if nearest is not None:
        sets.append(frozenset(p for p in pairs if p[1] == nearest(states[p[0]]) and p[0] != 0))
        sets.append(frozenset(p for p in pairs if p[1] != nearest(states[p[0]]) or p[0] == 0))
    seen = set()
    for S in sets:
        if S in seen or not S:
            continue
        seen.add(S)
        out.append(('reset', S, frozenset(pairs) - S))
    return out


def look_features(k, looks):
    """One coordinate per (look automaton, cell context (a, x), look state)."""
    out = []
    for name in looks:
        nb = LOOKS[name][0]
        for a in range(k):
            for x in range(N_SYMS):
                if (a, x) == (0, 0):
                    continue
                for b in range(nb):
                    out.append(('look', name, (a, x), b))
    return out


def side_matrix(feat, offset, d, a, x, left):
    """The d x d matrix for reading (a, x), as a dict {(i, j): value}.

    Left: row vector times matrix, l'_j = sum_i l_i A[i][j]. Right: matrix
    times column vector, r'_i = sum_j A[i][j] r_j. Coordinates of the other
    side are left as they are."""
    A = {(i, i): 1 for i in range(d)}
    pos = {ft: offset + f for f, ft in enumerate(feat) if ft[0] == 'look'}
    for f, ft in enumerate(feat):
        c = offset + f
        if ft[0] == 'look':
            _, name, ax, b = ft
            b2 = LOOKS[name][2](b, x)
            del A[(c, c)]
            j = pos[('look', name, ax, b2)]
            key = (c, j) if left else (j, c)
            A[key] = A.get(key, 0) + 1
            continue
        if ft[0] == 'count':
            if (a, x) in ft[1]:
                A[(0, c) if left else (c, 0)] = 1
        else:
            S, counted = ft[1], ft[2]
            if (a, x) in S:
                del A[(c, c)]
            elif (a, x) in counted:
                A[(0, c) if left else (c, 0)] = 1
    if (a, x) != (0, 0):
        for name in {ft[1] for ft in feat if ft[0] == 'look'}:
            j = pos[('look', name, (a, x), look_start(name, x))]
            A[(0, j) if left else (j, 0)] = 1
    return A


# ---- transitions -------------------------------------------------------------

def transitions(T, kL, kR, dL, dR, marked):
    """Every transition `Rank.check` looks at: (kind, src class, dst class, side matrix args).

    R: (a, q, s, b'=bp, x) source (a, q, s, dR[bp, x]), target (dL[a, w], q', x, bp);
       X = W_src . aR(bp, x), Y = aL(a, w) . W_dst.
    L: (ap, x, q, s, b) source (dL[ap, x], q, s, b), target (ap, q', x, dR[b, w]);
       X = aL(ap, x) . W_src, Y = W_dst . aR(b, w)."""
    def cls(a, q, s, b):
        return ((a * M_STATES + q) * N_SYMS + s) * kR + b
    out = []
    for q in range(M_STATES):
        for s in range(N_SYMS):
            tr = T[q, s]
            if tr is None:
                continue
            w, d, q2 = tr
            if d == 1:
                for a in range(kL):
                    for bp in range(kR):
                        for x in range(N_SYMS):
                            src = cls(a, q, s, dR[bp * N_SYMS + x])
                            dst = cls(dL[a * N_SYMS + w], q2, x, bp)
                            if marked[src] or marked[dst]:
                                continue
                            out.append(('R', src, dst, (bp, x), (a, w)))
            else:
                for ap in range(kL):
                    for x in range(N_SYMS):
                        for b in range(kR):
                            src = cls(dL[ap * N_SYMS + x], q, s, b)
                            dst = cls(ap, q2, x, dR[b * N_SYMS + w])
                            if marked[src] or marked[dst]:
                                continue
                            out.append(('L', src, dst, (ap, x), (b, w)))
    return out


def matmul_expr(P, Q):
    """Product of two matrices whose entries are dicts var->coef or plain ints,
    each given as {(i, j): entry}; one side is constant."""
    out = {}
    byrow = {}
    for (k, j), v in Q.items():
        byrow.setdefault(k, []).append((j, v))
    for (i, k), u in P.items():
        for j, v in byrow.get(k, ()):
            e = out.setdefault((i, j), {})
            if isinstance(u, dict):
                for var, c in u.items():
                    e[var] = e.get(var, 0) + c * v
            else:
                for var, c in v.items():
                    e[var] = e.get(var, 0) + u * c
    return out


class Problem:
    def __init__(self, spec, comps, cross=False, closed=None, looks=None):
        self.spec = spec
        self.T = parse(spec)
        if closed is not None:
            f = closed.split('\t')
            kL0, kR0 = int(f[1]), int(f[2])
            dL0 = [int(v) for v in f[3].split(',')]
            dR0 = [int(v) for v in f[4].split(',')]
            classes0 = kL0 * M_STATES * N_SYMS * kR0
            marked0 = unpack_bits(f[5], classes0)
            sL, self.dL, nearL = product(comps, dL0)
            sR, self.dR, nearR = product(comps, dR0)
            self.kL, self.kR = len(sL), len(sR)
            self.marked = [False] * (self.kL * M_STATES * N_SYMS * self.kR)
            for a in range(self.kL):
                for q in range(M_STATES):
                    for s in range(N_SYMS):
                        for b in range(self.kR):
                            c0 = ((sL[a][-1] * M_STATES + q) * N_SYMS + s) * kR0 + sR[b][-1]
                            self.marked[((a * M_STATES + q) * N_SYMS + s) * self.kR + b] = marked0[c0]
        else:
            sL, self.dL, nearL = product(comps)
            sR, self.dR, nearR = product(comps)
            self.kL, self.kR = len(sL), len(sR)
            self.marked = [False] * (self.kL * M_STATES * N_SYMS * self.kR)
        if looks:
            self.fL = look_features(self.kL, looks)
            self.fR = look_features(self.kR, looks)
        else:
            self.fL = features(self.kL, self.dL, sL, nearL)
            self.fR = features(self.kR, self.dR, sR, nearR)
        self.d = 1 + len(self.fL) + len(self.fR)
        self.offL, self.offR = 1, 1 + len(self.fL)
        self.aL = {(a, x): side_matrix(self.fL, self.offL, self.d, a, x, True)
                   for a in range(self.kL) for x in range(N_SYMS)}
        self.aR = {(b, x): side_matrix(self.fR, self.offR, self.d, b, x, False)
                   for b in range(self.kR) for x in range(N_SYMS)}
        self.classes = self.kL * M_STATES * N_SYMS * self.kR
        self.entries = [(0, 0)] + [(self.offL + i, 0) for i in range(len(self.fL))] + \
                       [(0, self.offR + j) for j in range(len(self.fR))]
        if cross:
            self.entries += [(self.offL + i, self.offR + j) for i in range(len(self.fL))
                             for j in range(len(self.fR))]
        self.E = len(self.entries)
        self.trans = transitions(self.T, self.kL, self.kR, self.dL, self.dR, self.marked)
        self.cons = [self.constraint(t) for t in self.trans]

    def var(self, c, e):
        return c * self.E + e

    def W(self, c):
        return {ij: {self.var(c, e): 1} for e, ij in enumerate(self.entries)}

    def constraint(self, t):
        """{(i, j): {var: coef}} for X - Y, entry by entry."""
        kind, src, dst, p1, p2 = t
        if kind == 'R':
            X = matmul_expr(self.W(src), self.aR[p1])
            Y = matmul_expr(self.aL[p2], self.W(dst))
        else:
            X = matmul_expr(self.aL[p1], self.W(src))
            Y = matmul_expr(self.W(dst), self.aR[p2])
        D = {}
        for k in set(X) | set(Y):
            e = dict(X.get(k, {}))
            for v, c in Y.get(k, {}).items():
                e[v] = e.get(v, 0) - c
            e = {v: c for v, c in e.items() if c}
            if e:
                D[k] = e
        return D

    def solve_level(self, live, verbose=False):
        """Largest set of live transitions some W can be strict on, weak on all live."""
        nv = self.classes * self.E
        nl = len(live)
        rows, cols, vals, rhs = [], [], [], []
        r = 0
        for li, t in enumerate(live):
            D = self.cons[t]
            for k, e in D.items():
                # -(X - Y) <= -s  for (0,0);  -(X - Y) <= 0 otherwise
                for v, c in e.items():
                    rows.append(r); cols.append(v); vals.append(-c)
                if k == (0, 0):
                    rows.append(r); cols.append(nv + li); vals.append(1)
                rhs.append(0)
                r += 1
            if (0, 0) not in D:
                # X00 - Y00 is identically 0: cannot be strict
                rows.append(r); cols.append(nv + li); vals.append(1); rhs.append(0); r += 1
        A = coo_matrix((vals, (rows, cols)), shape=(r, nv + nl)).tocsr()
        cobj = np.zeros(nv + nl)
        cobj[nv:] = -1
        bounds = [(0, None)] * nv + [(0, 1)] * nl
        res = linprog(cobj, A_ub=A, b_ub=np.array(rhs, dtype=float), bounds=bounds, method='highs')
        if res.status != 0:
            return None, None
        strict = [live[i] for i in range(nl) if res.x[nv + i] > 0.5]
        if not strict:
            return [], None
        # second program: strict set fixed at 1, entries as small as possible
        sset = set(strict)
        rows, cols, vals, rhs = [], [], [], []
        r = 0
        for t in live:
            D = self.cons[t]
            for k, e in D.items():
                for v, c in e.items():
                    rows.append(r); cols.append(v); vals.append(-c)
                rhs.append(-1 if (k == (0, 0) and t in sset) else 0)
                r += 1
        A = coo_matrix((vals, (rows, cols)), shape=(r, nv)).tocsr()
        res = linprog(np.ones(nv), A_ub=A, b_ub=np.array(rhs, dtype=float), bounds=[(0, None)] * nv,
                      method='highs')
        if res.status != 0:
            return None, None
        x = res.x
        # exact: round, scaling up if needed
        for scale in (1, 2, 3, 4, 6, 12, 60, 840):
            xi = [int(round(v * scale)) for v in x]
            if self.exact_ok(xi, live, sset):
                return strict, xi
        # rationals from floats as a last resort
        fr = [Fraction(v).limit_denominator(10 ** 6) for v in x]
        den = 1
        for f in fr:
            den = den * f.denominator // np.gcd(den, f.denominator)
        xi = [int(f * den) for f in fr]
        if self.exact_ok(xi, live, sset):
            return strict, xi
        return None, None

    def exact_ok(self, xi, live, sset):
        if any(v < 0 for v in xi):
            return False
        for t in live:
            for k, e in self.cons[t].items():
                val = sum(c * xi[v] for v, c in e.items())
                if k == (0, 0) and t in sset:
                    if val < 1:
                        return False
                elif val < 0:
                    return False
        return True

    def search(self, max_levels=60, verbose=False):
        live = list(range(len(self.trans)))
        levels = []
        while live and len(levels) < max_levels:
            strict, xi = self.solve_level(live, verbose)
            if strict is None:
                return levels, live, 'lp-failed'
            if not strict:
                return levels, live, 'stuck'
            levels.append(xi)
            s = set(strict)
            live = [t for t in live if t not in s]
            if verbose:
                print('  level %d: strict on %d, %d live' % (len(levels), len(strict), len(live)),
                      file=sys.stderr)
        return levels, live, 'ok' if not live else 'max-levels'

    # ---- certificate ----------------------------------------------------------

    def level_tables(self, xi):
        """The level restricted to the features it uses: (d, l0, r0, aL, aR, w) flat lists."""
        usedL, usedR = set(), set()
        for c in range(self.classes):
            for e, (i, j) in enumerate(self.entries):
                if xi[self.var(c, e)]:
                    if i >= self.offL and i < self.offR:
                        usedL.add(i)
                    if j >= self.offR:
                        usedR.add(j)
        coords = [0] + sorted(usedL) + sorted(usedR)
        pos = {c: k for k, c in enumerate(coords)}
        d = len(coords)
        l0 = [1] + [0] * (d - 1)
        r0 = [1] + [0] * (d - 1)
        aL = []
        for a in range(self.kL):
            for x in range(N_SYMS):
                A = self.aL[a, x]
                for i in coords:
                    for j in coords:
                        aL.append(A.get((i, j), 0))
        aR = []
        for b in range(self.kR):
            for x in range(N_SYMS):
                A = self.aR[b, x]
                for i in coords:
                    for j in coords:
                        aR.append(A.get((i, j), 0))
        w = []
        emap = {ij: e for e, ij in enumerate(self.entries)}
        for c in range(self.classes):
            for i in coords:
                for j in coords:
                    e = emap.get((i, j))
                    w.append(xi[self.var(c, e)] if e is not None else 0)
        return d, l0, r0, aL, aR, w

    def cert_line(self, levels):
        dl = ','.join(map(str, self.dL))
        dr = ','.join(map(str, self.dR))
        marked = bits_hex(self.marked)
        parts = []
        for xi in levels:
            d, l0, r0, aL, aR, w = self.level_tables(xi)
            mx = max(l0 + r0 + aL + aR + w)
            bits = max(1, mx.bit_length())
            parts.append('%d:%d:%s:%s:%s:%s:%s' % (d, bits, packed_hex(l0, bits), packed_hex(r0, bits),
                                                  packed_hex(aL, bits), packed_hex(aR, bits),
                                                  packed_hex(w, bits)))
        return '%s\t%d\t%d\t%s\t%s\t%s\t%s' % (self.spec, self.kL, self.kR, dl, dr, marked, ';'.join(parts))


def packed_hex(vals, bits):
    v = 0
    for i, x in enumerate(vals):
        assert 0 <= x < (1 << bits)
        v |= x << (i * bits)
    return hex(v)


def bits_hex(flags):
    return packed_hex([1 if f else 0 for f in flags], 1)


def unpack_bits(text, count):
    v = int(text, 16)
    return [bool((v >> i) & 1) for i in range(count)]


def describe(P, t):
    kind, src, dst, p1, p2 = P.trans[t]
    def unc(c):
        b = c % P.kR; c //= P.kR
        s = c % N_SYMS; c //= N_SYMS
        q = c % M_STATES; a = c // M_STATES
        return '(%d,%s,%d,%d)' % (a, 'ABCD'[q], s, b)
    return '%s %s -> %s' % (kind, unc(src), unc(dst))


def main():
    a = sys.argv[1:]
    if not a:
        sys.exit(__doc__)
    spec = a[0]
    comps, cross, closed, out, maxl, verbose, looks = ['nb', 'n1'], False, None, None, 60, False, None
    i = 1
    while i < len(a):
        if a[i] == '--dfa':
            comps = a[i + 1].split(','); i += 2
        elif a[i] == '--look':
            looks = a[i + 1].split(','); i += 2
        elif a[i] == '--cross':
            cross = True; i += 1
        elif a[i] == '--closed':
            closed = a[i + 1]; i += 2
        elif a[i] == '--out':
            out = a[i + 1]; i += 2
        elif a[i] == '--max-levels':
            maxl = int(a[i + 1]); i += 2
        elif a[i] == '-v':
            verbose = True; i += 1
        else:
            sys.exit('unknown ' + a[i])
    P = Problem(spec, comps, cross, closed, looks)
    if verbose:
        print('%s: sides %dx%d, d=%d, %d classes, %d transitions' % (
            spec, P.kL, P.kR, P.d, P.classes, len(P.trans)), file=sys.stderr)
    levels, live, why = P.search(maxl, verbose)
    if why == 'ok':
        line = P.cert_line(levels)
        dims = [P.level_tables(x)[0] for x in levels]
        print('%s\tOK\t%s\t%d levels\tdims %s' % (spec, ','.join(comps), len(levels), dims))
        if out:
            with open(out, 'a') as f:
                f.write(line + '\n')
    else:
        print('%s\tNO\t%s\t%s after %d levels, %d live' % (spec, ','.join(comps), why, len(levels), len(live)))
        if verbose:
            for t in live[:40]:
                print('  ' + describe(P, t), file=sys.stderr)


if __name__ == '__main__':
    main()
