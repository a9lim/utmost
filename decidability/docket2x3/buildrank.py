"""Build a rank level by level from side matrices chosen by hand.

The rank search looks for the side matrices and the class matrices of a level
together, with entries of one or two bits. Here the side matrices are given
(they come from an analysis of the machine: a count, a distance, a number of
walls) and the class matrices are what is left. With the side matrices fixed,
every condition of `Rank.check` is a linear inequality between entries of the
class matrices, so a level is a linear program: make as many of the remaining
transitions strict as possible, then take the smallest integer solution.

    P = Problem(spec, dl, dr)            # closed set: the largest one over the sides
    P.level(d, l0, r0, AL, AR)           # solves W, drops the strict transitions
    P.line()                             # the certificate as a `--certs` line

Indexing follows `lean/Utmost/Rank.lean`: `AL[a][x]` is the matrix for a left
half-tape of class `a` extended at its near end by the cell `x` (row vectors),
`AR[b][x]` the same on the right (column vectors), and the value of a
configuration is `l · W[a][q][s][b] · r`.

Run with the shared environment: `~/.venv/bin/python`.
"""
import itertools
import sys
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, csr_matrix, coo_matrix, kron, vstack


def parse(spec):
    """`1LA---2LB_1LA2RB0RB` to `trans[q][s]`: `None` or `(write, dir, next)`."""
    rows = spec.split('_')
    n = len(rows[0]) // 3
    trans = []
    for row in rows:
        r = []
        for s in range(n):
            t = row[3 * s:3 * s + 3]
            r.append(None if t == '---' else (int(t[0]), t[1], ord(t[2]) - 65))
        trans.append(r)
    return trans, len(rows), n


class Problem:
    def __init__(self, spec, dl, dr, marked=None):
        self.spec = spec
        self.trans, self.m, self.n = parse(spec)
        self.dl, self.dr = dl, dr
        self.kl, self.kr = len(dl), len(dr)
        assert dl[0][0] == 0 and dr[0][0] == 0
        self.marked = self.closure() if marked is None else marked
        self.levels = []
        self.rest = self.transitions()

    def classes(self):
        return itertools.product(range(self.kl), range(self.m), range(self.n), range(self.kr))

    def steps(self, c):
        """Every class a step from class `c` can reach, with the cell that
        comes into view and the classes of the half-tapes behind it."""
        a, q, s, b = c
        t = self.trans[q][s]
        if t is None:
            return
        w, d, q2 = t
        if d == 'R':
            for b2 in range(self.kr):
                for x in range(self.n):
                    if self.dr[b2][x] == b:
                        yield ('R', c, (self.dl[a][w], q2, x, b2), (a, w), (b2, x))
        else:
            for a2 in range(self.kl):
                for x in range(self.n):
                    if self.dl[a2][x] == a:
                        yield ('L', c, (a2, q2, x, self.dr[b][w]), (b, w), (a2, x))

    def closure(self):
        """The largest set of classes closed under steps with no halting class."""
        marked = {c: self.trans[c[1]][c[2]] is not None for c in self.classes()}
        changed = True
        while changed:
            changed = False
            for c in self.classes():
                if marked[c] and any(not marked[st[2]] for st in self.steps(c)):
                    marked[c] = False
                    changed = True
        return marked

    def transitions(self):
        out = []
        for c in self.classes():
            if self.marked[c]:
                continue
            for st in self.steps(c):
                if not self.marked[st[2]]:
                    out.append(st)
        return out

    def sides(self, st, lv):
        """For a transition, the two products as lists of `(coefficient
        matrix placement)`: returns `(src, dst, pre, post)` such that the
        condition is `pre_src · W[src] · post_src ≥ pre_dst · W[dst] · post_dst`."""
        d = lv['d']
        I = np.eye(d, dtype=object)
        kind, src, dst, near, far = st
        if kind == 'R':
            # W[src] · AR[b'][x]  ≥  AL[a][w] · W[dst]
            return (I, lv['AR'][far[0]][far[1]]), (lv['AL'][near[0]][near[1]], I)
        # AL[a'][x] · W[src]  ≥  W[dst] · AR[b][w]
        return (lv['AL'][far[0]][far[1]], I), (I, lv['AR'][near[0]][near[1]])

    def well_formed(self, lv):
        d = lv['d']
        assert d > 0 and lv['l0'][0] > 0 and lv['r0'][0] > 0
        for a in range(self.kl):
            for x in range(self.n):
                assert lv['AL'][a][x][0][0] > 0, ('AL', a, x)
        for b in range(self.kr):
            for x in range(self.n):
                assert lv['AR'][b][x][0][0] > 0, ('AR', b, x)
        l0 = np.array(lv['l0'], dtype=object)
        r0 = np.array(lv['r0'], dtype=object)
        assert list(l0 @ lv['AL'][0][0]) == list(l0), 'l0 is not fixed by a blank cell'
        assert list(lv['AR'][0][0] @ r0) == list(r0), 'r0 is not fixed by a blank cell'

    def level(self, d, l0, r0, AL, AR, name='', want=None, bound=None, integer=True, quiet=False):
        """Solve the class matrices of a level with these side matrices: weak
        on every remaining transition, strict on as many as possible. `want`
        optionally restricts which remaining transitions may count as strict
        (a predicate on the transition). Returns the number made strict."""
        AL = [[np.array(M, dtype=object) for M in row] for row in AL]
        AR = [[np.array(M, dtype=object) for M in row] for row in AR]
        lv = {'d': d, 'l0': list(l0), 'r0': list(r0), 'AL': AL, 'AR': AR}
        self.well_formed(lv)
        cls = [c for c in self.classes() if not self.marked[c]]
        base = {c: i * d * d for i, c in enumerate(cls)}
        nw = len(cls) * d * d
        rest = self.rest
        nt = len(rest)
        # One block of d*d rows per transition: vec(pre_s W[src] post_s) -
        # vec(pre_d W[dst] post_d), by Kronecker products, and -1 on the
        # transition's own variable in the row of entry (0, 0).
        blocks = []
        top = []
        for t, st in enumerate(rest):
            (pre_s, post_s), (pre_d, post_d) = self.sides(st, lv)
            f = lambda M: csr_matrix(np.array(M, dtype=float))
            ks = kron(f(pre_s), f(post_s).T).tocoo()
            kd = kron(f(pre_d), f(post_d).T).tocoo()
            block = coo_matrix(
                (np.concatenate([ks.data, -kd.data]),
                 (np.concatenate([ks.row, kd.row]),
                  np.concatenate([ks.col + base[st[1]], kd.col + base[st[2]]]))),
                shape=(d * d, nw + nt))
            blocks.append(block)
            top.append(t * d * d)
        A = vstack(blocks).tolil() if blocks else lil_matrix((0, nw + nt))
        for t, r in enumerate(top):
            A[r, nw + t] = -1
        A = A.tocsr()
        nrows = A.shape[0]
        rows = [(None, (r // (d * d)) if r % (d * d) == 0 else None) for r in range(nrows)]
        ub = [0 if (want is not None and not want(st)) else 1 for st in rest]
        c = np.concatenate([np.zeros(nw), -np.ones(nt)])
        res = linprog(c, A_ub=-A, b_ub=np.zeros(len(rows)),
                      bounds=[(0, None)] * nw + [(0, u) for u in ub], method='highs')
        if res.status != 0:
            raise RuntimeError(f'level {name}: {res.message}')
        strict = [res.x[nw + t] > 0.5 for t in range(nt)]
        if not quiet:
            print(f'level {name} (d = {d}): strict on {sum(strict)} of {nt} remaining transitions',
                  file=sys.stderr)
        if not any(strict):
            return 0
        # Smallest solution with that strict set.
        lo = np.zeros(len(rows))
        A2 = A[:, :nw]
        for r, (row, t) in enumerate(rows):
            if t is not None and strict[t]:
                lo[r] = 1
        cons = LinearConstraint(A2, lo, np.inf)
        if integer:
            res2 = milp(np.ones(nw), constraints=cons, integrality=np.ones(nw),
                        bounds=Bounds(0, bound if bound else np.inf), options={'time_limit': 120})
            if res2.x is None:
                raise RuntimeError(f'level {name}: no integer solution found ({res2.message})')
            W = [int(round(v)) for v in res2.x]
        else:
            res2 = linprog(np.ones(nw), A_ub=-A2, b_ub=-lo, bounds=[(0, None)] * nw, method='highs')
            W = list(res2.x)
        lv['W'] = {c: np.array(W[base[c]:base[c] + d * d], dtype=object).reshape(d, d) for c in cls}
        if integer:
            self.verify(lv, rest, strict)
        self.levels.append(lv)
        self.rest = [st for st, s in zip(rest, strict) if not s]
        return sum(strict)

    def verify(self, lv, rest, strict):
        """Exact check of a level on the transitions it was solved for."""
        for st, s in zip(rest, strict):
            (pre_s, post_s), (pre_d, post_d) = self.sides(st, lv)
            X = pre_s @ lv['W'][st[1]] @ post_s
            Y = pre_d @ lv['W'][st[2]] @ post_d
            assert (X >= Y).all(), ('not weak', st)
            assert not s or X[0][0] > Y[0][0], ('not strict', st)

    def show_rest(self, limit=40):
        names = 'AB'
        for st in self.rest[:limit]:
            kind, src, dst, near, far = st
            print(f'  {kind} L{src[0]} {names[src[1]]}{src[2]} R{src[3]} -> '
                  f'L{dst[0]} {names[dst[1]]}{dst[2]} R{dst[3]}  (cell in view {far[1]})')
        if len(self.rest) > limit:
            print(f'  ... {len(self.rest) - limit} more')

    # ----- output -----

    def packed(self, fields, bits):
        v = 0
        for i, f in enumerate(fields):
            assert 0 <= f < (1 << bits)
            v |= int(f) << (i * bits)
        return '0x' + format(v, 'x')

    def line(self):
        """The certificate as one line of a `--certs` file."""
        m, n, kl, kr = self.m, self.n, self.kl, self.kr
        marked = [self.marked[c] for c in self.classes()]
        parts = []
        for lv in self.levels:
            d = lv['d']
            al = [int(lv['AL'][a][x][i][j]) for a in range(kl) for x in range(n)
                  for i in range(d) for j in range(d)]
            ar = [int(lv['AR'][b][x][i][j]) for b in range(kr) for x in range(n)
                  for i in range(d) for j in range(d)]
            zero = np.zeros((d, d), dtype=object)
            w = [int(lv['W'].get(c, zero)[i][j]) for c in self.classes()
                 for i in range(d) for j in range(d)]
            top = max(al + ar + w + list(lv['l0']) + list(lv['r0']))
            bits = max(1, int(top).bit_length())
            p = lambda f: self.packed(f, bits)
            parts.append(f"{d}:{bits}:{p(lv['l0'])}:{p(lv['r0'])}:{p(al)}:{p(ar)}:{p(w)}")
        flat = lambda t: ','.join(str(v) for row in t for v in row)
        return '\t'.join([self.spec, str(kl), str(kr), flat(self.dl), flat(self.dr),
                          self.packed([int(b) for b in marked], 1), ';'.join(parts)])

    def weight(self):
        unmarked = sum(1 for c in self.classes() if not self.marked[c])
        return unmarked * self.n * (1 + sum(lv['d'] ** 2 for lv in self.levels))


def additive(kl, kr, n, left, right):
    """Side matrices of a level of dimension 2 that adds up one number per
    cell: `left[a][x]` on the left and `right[b][x]` on the right, each `None`
    to reset the sum to zero. Vectors are `(1, sum)`."""
    def L(v):
        return [[1, 0], [0, 0]] if v is None else [[1, v], [0, 1]]
    def R(v):
        return [[1, 0], [0, 0]] if v is None else [[1, 0], [v, 1]]
    return ([[L(left[a][x]) for x in range(n)] for a in range(kl)],
            [[R(right[b][x]) for x in range(n)] for b in range(kr)])
