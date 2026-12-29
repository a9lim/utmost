"""The phase-exact SRS over every placement at once: world lines as affine
functions of free integer parameters, branching on lattice cosets.

wl.py fires one configuration.  Here a seed's objects have world lines
v_i(z) = c_i + A_i z, z in Z^k (one ether-consistent placement per z: an
object right of another may sit at any v in base + L, L = <(3,2), (4,-2)>
the ether lattice).  When an adjacent approaching pair (X, Y) fires, its
class (v_Y - v_X mod <P_X, P_Y>) is a homomorphism of z onto a finite group
plus a constant, so the parameter space splits into cosets of the kernel,
one per reachable class.  On each coset the catalogue's translation tau is
affine in the new parameter (integral, checked), so the products' world
lines are affine too, and the exploration goes on in the coset's own
coordinates z = z0 + K w.  Every order of events is explored.  So one run
covers every placement of the seed's free objects: a finite tree means
every phase-exact derivation of every placement is finite.

    python3 -I symb.py BASE.pkl COMP.pkl SEED [cap]
SEED: types left to right, e.g. C1,F,F (all relative placements free), or
'core' for Ebar + Bbar_w8n25 in class (3, 9) with an F free on the right.
"""
import os
import sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import wl                     # noqa: E402
import st                     # noqa: E402

LB = ((3, 4), (2, -2))        # columns (3, 2) and (4, -2): the ether lattice


def matmul(A, B):
    return tuple(tuple(sum(A[i][t] * B[t][j] for t in range(len(B))) for j in range(len(B[0])))
                 for i in range(len(A)))


def matvec(A, z):
    return tuple(sum(a * b for a, b in zip(row, z)) for row in A)


def int_kernel(Q, N):
    """Basis (as columns of a k x k matrix) of {z in Z^k : Q z = 0 mod N},
    Q a list of integer rows of length k."""
    k = len(Q[0])
    r = len(Q)
    # columns of [Q | N I_r], with a unimodular transform U tracked
    cols = [[Q[i][j] for i in range(r)] for j in range(k)] + \
           [[N if i == j else 0 for i in range(r)] for j in range(r)]
    n = len(cols)
    U = [[1 if i == j else 0 for i in range(n)] for j in range(n)]   # U[j] = column j of U
    piv = 0
    for row in range(r):
        # gcd-reduce entries cols[piv..][row] into cols[piv]
        while True:
            nz = [j for j in range(piv, n) if cols[j][row] != 0]
            if len(nz) <= 1:
                break
            jm = min(nz, key=lambda j: abs(cols[j][row]))
            for j in nz:
                if j == jm:
                    continue
                q = cols[j][row] // cols[jm][row]
                cols[j] = [a - q * b for a, b in zip(cols[j], cols[jm])]
                U[j] = [a - q * b for a, b in zip(U[j], U[jm])]
        nz = [j for j in range(piv, n) if cols[j][row] != 0]
        if nz:
            j = nz[0]
            cols[piv], cols[j] = cols[j], cols[piv]
            U[piv], U[j] = U[j], U[piv]
            piv += 1
    ker = [U[j][:k] for j in range(piv, n)]
    assert len(ker) == k, (Q, N, ker)
    # as a k x k matrix with these as columns
    return tuple(tuple(ker[j][i] for j in range(k)) for i in range(k))


class Obj:
    __slots__ = ('n', 'c', 'A')

    def __init__(self, n, c, A):
        self.n, self.c, self.A = n, c, A

    def sub(self, z0, K):
        dz = matvec(self.A, z0)
        return Obj(self.n, (self.c[0] + dz[0], self.c[1] + dz[1]), matmul(self.A, K))

    def at(self, z):
        dz = matvec(self.A, z)
        return (self.c[0] + dz[0], self.c[1] + dz[1])


class Symb:
    def __init__(self, m):
        self.m = m
        self.cache = {}

    def branches(self, X, Y):
        """Every class the pair can take over the current parameter space:
        [(class, z0, K)] with z = z0 + K w the coset of that class."""
        m = self.m
        (px, dx), (py, dy) = m.per(X.n), m.per(Y.n)
        (a, b), (_, c) = st.hnf([(px, dx), (py, dy)])
        k = len(X.A[0])
        D0 = (Y.c[0] - X.c[0], Y.c[1] - X.c[1])
        M = tuple(tuple(Y.A[i][j] - X.A[i][j] for j in range(k)) for i in range(2))
        basis = ((a, b), (0, c))
        start = st.reduce(D0, basis)
        gens = [st.reduce((M[0][j], M[1][j]), basis) for j in range(k)]
        reach = {start: (0,) * k}
        todo = [start]
        while todo:
            g = todo.pop()
            zg = reach[g]
            for j, h in enumerate(gens):
                for s in (1, -1):
                    g2 = st.reduce((g[0] + s * h[0], g[1] + s * h[1]), basis)
                    if g2 not in reach:
                        z2 = list(zg)
                        z2[j] += s
                        reach[g2] = tuple(z2)
                        todo.append(g2)
        # kernel of z -> M z mod <(a, b), (0, c)>: with B = [[a, 0], [b, c]],
        # B^-1 = [[c, 0], [-b, a]] / (a c)
        Q = [[c * M[0][j] for j in range(k)], [-b * M[0][j] + a * M[1][j] for j in range(k)]]
        K = int_kernel(Q, a * c)
        return [(g, z0, K) for g, z0 in reach.items()]

    def fire(self, X, Y, cls):
        """Products of X + Y in class cls (objects already on its coset), as
        Obj, or None if the class leaves the model."""
        m = self.m
        tab = m.cat.get((X.n, Y.n))
        if tab is None or cls not in tab:
            return None
        v1, v2, out, ok = tab[cls]
        if not ok:
            return None
        names = [m.name(n) for n, v in out]
        if any(nm not in m.types for nm in names):
            return None
        (px, dx), (py, dy) = m.per(X.n), m.per(Y.n)
        det = px * dy - dx * py
        k = len(X.A[0])
        D0 = (Y.c[0] - X.c[0] - (v2[0] - v1[0]), Y.c[1] - X.c[1] - (v2[1] - v1[1]))
        an = D0[0] * dy - D0[1] * py
        assert an % det == 0, (X.n, Y.n, cls)
        a0 = an // det
        alin = []
        for j in range(k):
            Mt = Y.A[0][j] - X.A[0][j]
            Mx = Y.A[1][j] - X.A[1][j]
            q = Mt * dy - Mx * py
            assert q % det == 0, (X.n, Y.n, cls, 'lin')
            alin.append(q // det)
        t0 = (X.c[0] - v1[0] + a0 * px, X.c[1] - v1[1] + a0 * dx)
        At = (tuple(X.A[0][j] + px * alin[j] for j in range(k)),
              tuple(X.A[1][j] + dx * alin[j] for j in range(k)))
        return [Obj(nm, (v[0] + t0[0], v[1] + t0[1]), At) for nm, (n, v) in zip(names, out)]


def explore(sy, word, cap=10 ** 6, mark=None, maxd=None):
    """Every derivation of `word` (list of Obj, shared parameter) in every
    order, over every parameter value.  Returns stats: nodes, longest
    derivation, most `mark` firings on one derivation, exits by pair,
    end type-words, capped.  With `maxd`, a branch that reaches depth maxd
    is cut there and counted in `deep` (the first one kept in `deep_path`,
    its type-words), and the search goes on with the others."""
    m = sy.m
    stats = dict(nodes=0, depth=0, marks=0, exits=Counter(), ends=Counter(), capped=False,
                 deep=0, deep_path=None)
    path = []

    def go(w, d, marks):
        stats['nodes'] += 1
        if stats['nodes'] > cap:
            stats['capped'] = True
            return
        path[d:] = [' '.join(o.n for o in w)]
        if maxd is not None and d >= maxd:
            stats['deep'] += 1
            stats['deep_path'] = stats['deep_path'] or list(path)
            return
        stats['depth'] = max(stats['depth'], d)
        stats['marks'] = max(stats['marks'], marks)
        moved = False
        for i in range(len(w) - 1):
            X, Y = w[i], w[i + 1]
            if not m.approaching(X.n, Y.n):
                continue
            for cls, z0, K in sy.branches(X, Y):
                w2 = [o.sub(z0, K) for o in w]
                prods = sy.fire(w2[i], w2[i + 1], cls)
                if prods is None:
                    stats['exits'][(X.n, Y.n)] += 1
                    continue
                moved = True
                hit = int(mark is not None and (X.n, Y.n, cls) == mark)
                go(w2[:i] + prods + w2[i + 2:], d + 1, marks + hit)
                if stats['capped']:
                    return
        if not moved:
            stats['ends'][' '.join(o.n for o in w)] += 1

    go(list(word), 0, 0)
    return stats


def seed_free(m, names, ref=(0, 0)):
    """Objects with every relative placement free (ether-consistent): the
    first at `ref`, each next one anywhere in base + L."""
    k = 2 * (len(names) - 1)
    zero = ((0,) * k, (0,) * k)
    objs = [Obj(names[0], ref, zero)]
    for i in range(1, len(names)):
        prev = objs[-1]
        need = (st.left_phase(prev.n, prev.c) + st.LIB[prev.n].width) % 14
        x = 0
        while (x + 4 * 0) % 14 != need:
            x += 1
        A = [[0] * k, [0] * k]
        for r in range(2):
            A[r][2 * (i - 1)] = LB[r][0]
            A[r][2 * (i - 1) + 1] = LB[r][1]
        # ether phase of prev is constant on its coset (L preserves it)
        objs.append(Obj(names[i], (0, x), (tuple(A[0]), tuple(A[1]))))
    return objs


if __name__ == '__main__':
    m = wl.Model(sys.argv[1:3])
    sy = Symb(m)
    seed = sys.argv[3]
    cap = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 6
    mark = ('Ebar', 'Bbar_w8n25', (3, 9))
    if seed == 'core':
        v1, v2, out, ok = m.cat[('Ebar', 'Bbar_w8n25')][(3, 9)]
        zero = ((0, 0), (0, 0))
        need = (st.left_phase('Bbar_w8n25', v2) + st.LIB['Bbar_w8n25'].width) % 14
        x = next(x for x in range(14) if x % 14 == need)
        word = [Obj('Ebar', v1, zero), Obj('Bbar_w8n25', v2, zero), Obj('F', (0, x), LB)]
    else:
        word = seed_free(m, seed.split(','))
    r = explore(sy, word, cap, mark)
    print(seed, 'nodes', r['nodes'], 'longest', r['depth'], 'most core firings', r['marks'],
          'CAPPED' if r['capped'] else 'complete')
    print('  exits', dict(r['exits'].most_common(8)))
    print('  ends', r['ends'].most_common(8))
