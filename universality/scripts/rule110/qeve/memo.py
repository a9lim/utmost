"""symb.py's every-placement, every-order exploration, memoised.

symb.explore walks the tree of derivations, so k independent events are
walked in all k! orders.  Here a node is the configuration together with
its coset of placements, in a canonical form, and each node is expanded
once: the derivations form a DAG, and its node count is the number of
distinct (configuration, coset) pairs reachable, not the number of paths.

Canonical form.  The run keeps, beside the objects, the map from the
node's own parameter w to the seed's z: z = Z0 + K w.  The coset
{Z0 + K w} is put in a canonical basis H (column Hermite form of K) and
representative Z0' (Z0 reduced mod H), and the objects are rewritten in
the new coordinates w', with w = s + U w'.  Two orders of independent
events reach the same coset and the same objects, so the same key.

A node already on the DFS stack would be an exact cycle (an infinite
derivation); none is expected, since an event moves its products forward
in time, but it is checked.  Branches deeper than MAXD are cut and
reported, as in sweep3.py (the C3 cavity's tree is infinite along one
nested chain of cosets).  A cut branch counts as the cavity when its last
TAIL words all hold one of the cavity's three words; the verdict is
`cavity` only when every cut branch is.

    python3 -I memo.py CAP MAXD OUT.tsv 'W1 W2 W3' ['W1 W2 W3' ...] -- BASE.pkl COMP.pkl ...
    python3 -I memo.py CAP MAXD OUT.tsv @capped SWEEP.tsv -- BASE.pkl ...   (the seeds marked capped there)
OUT.tsv: seed, distinct nodes, longest derivation, exits, verdict
"""
import os
import sys
import time
from collections import Counter
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'finite'))
import wl                     # noqa: E402
import symb                   # noqa: E402

sys.setrecursionlimit(100000)
TAIL = 9                      # a cut branch is the cavity when its last TAIL words all hold it
CAV = ('C3 A_w4n12 Ebar', 'C3 Bbar_w10n19 F', 'C3 A_w4n12 A F',
       'G1 A_w4n12 Ebar', 'G1 Bbar_w10n19 F', 'G1 A_w4n12 A F')


def hnf_cols(K):
    """Column Hermite normal form of a nonsingular integer k x k matrix K
    (tuple of rows): returns (H, U) with H = K U, U unimodular, H lower
    triangular with positive diagonal and 0 <= H[i][j] < H[i][i] for j < i."""
    k = len(K)
    H = [list(r) for r in K]
    U = [[int(i == j) for j in range(k)] for i in range(k)]

    def colop(j, i, q):          # col j -= q * col i
        for r in range(k):
            H[r][j] -= q * H[r][i]
            U[r][j] -= q * U[r][i]

    def swap(i, j):
        for r in range(k):
            H[r][i], H[r][j] = H[r][j], H[r][i]
            U[r][i], U[r][j] = U[r][j], U[r][i]

    for r in range(k):
        # make H[r][r] the gcd of H[r][r..k-1], zeros right of it
        while True:
            nz = [j for j in range(r, k) if H[r][j] != 0]
            if len(nz) <= 1:
                break
            jm = min(nz, key=lambda j: abs(H[r][j]))
            for j in nz:
                if j != jm:
                    colop(j, jm, H[r][j] // H[r][jm])
        nz = [j for j in range(r, k) if H[r][j] != 0]
        assert nz, 'singular'
        if nz[0] != r:
            swap(r, nz[0])
        if H[r][r] < 0:
            for t in range(k):
                H[t][r] = -H[t][r]
                U[t][r] = -U[t][r]
        for j in range(r):
            colop(j, r, H[r][j] // H[r][r])
    return tuple(map(tuple, H)), tuple(map(tuple, U))


def solve_int(K, v):
    """K s = v for nonsingular integer K (exact, s must be integral)."""
    k = len(K)
    M = [[Fraction(K[i][j]) for j in range(k)] + [Fraction(v[i])] for i in range(k)]
    for c in range(k):
        p = next(r for r in range(c, k) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        for r in range(k):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    s = [M[i][k] / M[i][i] for i in range(k)]
    assert all(x.denominator == 1 for x in s)
    return tuple(int(x) for x in s)


class Node:
    __slots__ = ('objs', 'Z0', 'K')

    def __init__(self, objs, Z0, K):
        self.objs, self.Z0, self.K = objs, Z0, K

    def sub(self, z0, K2):
        """Restrict to w = z0 + K2 w2."""
        dz = symb.matvec(self.K, z0)
        Z0 = tuple(a + b for a, b in zip(self.Z0, dz))
        K = symb.matmul(self.K, K2)
        return Node([o.sub(z0, K2) for o in self.objs], Z0, K)

    def canon(self):
        H, U = hnf_cols(self.K)
        k = len(H)
        # reduce Z0 mod the lattice H Z^k (H lower triangular)
        Z = list(self.Z0)
        for r in range(k):
            q = Z[r] // H[r][r]
            if q:
                for t in range(k):
                    Z[t] -= q * H[t][r]
        Z = tuple(Z)
        s = solve_int(self.K, tuple(a - b for a, b in zip(Z, self.Z0)))
        objs = [o.sub(s, U) for o in self.objs]
        key = (H, Z, tuple((o.n, o.c, o.A) for o in objs))
        return Node(objs, Z, H), key


def explore(sy, word, cap, maxd):
    m = sy.m
    k = len(word[0].A[0])
    eye = tuple(tuple(int(i == j) for j in range(k)) for i in range(k))
    root, rkey = Node(list(word), (0,) * k, eye).canon()
    longest = {}                 # key -> longest derivation from it (None while on stack)
    stats = dict(nodes=0, capped=False, cycle=False, deep=0, deep_path=None, exits=Counter(),
                 ends=Counter(), deep_cav=0, deep_other=0, other_path=None)
    path = []

    def go(nd, key, d):
        if key in longest:
            if longest[key] is None:
                stats['cycle'] = True
                return 0
            return longest[key]
        stats['nodes'] += 1
        if stats['nodes'] > cap:
            stats['capped'] = True
            return 0
        path[d:] = [' '.join(o.n for o in nd.objs)]
        if d >= maxd:
            stats['deep'] += 1
            tail = path[max(0, d - TAIL + 1):d + 1]
            if len(tail) == TAIL and all(any(c in wd for c in CAV) for wd in tail):
                stats['deep_cav'] += 1
            else:
                stats['deep_other'] += 1
                stats['other_path'] = stats['other_path'] or list(path[:d + 1])
            stats['deep_path'] = stats['deep_path'] or list(path[:d + 1])
            return 0
        longest[key] = None
        best = 0
        moved = False
        w = nd.objs
        for i in range(len(w) - 1):
            X, Y = w[i], w[i + 1]
            if not m.approaching(X.n, Y.n):
                continue
            for cls, z0, K in sy.branches(X, Y):
                nd2 = nd.sub(z0, K)
                prods = sy.fire(nd2.objs[i], nd2.objs[i + 1], cls)
                if prods is None:
                    stats['exits'][(X.n, Y.n)] += 1
                    continue
                moved = True
                nd3, key3 = Node(nd2.objs[:i] + prods + nd2.objs[i + 2:], nd2.Z0, nd2.K).canon()
                best = max(best, 1 + go(nd3, key3, d + 1))
                if stats['capped']:
                    return best
        if not moved:
            stats['ends'][' '.join(o.n for o in w)] += 1
        longest[key] = best
        return best

    stats['longest'] = go(root, rkey, 0)
    return stats


if __name__ == '__main__':
    cap, maxd, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    i = sys.argv.index('--')
    args, pkls = sys.argv[4:i], sys.argv[i + 1:]
    if args[0] == '@capped':
        seeds = [l.split('\t')[0] for l in open(args[1]) if l.rstrip('\n').endswith('capped')]
    else:
        seeds = args
    m = wl.Model(pkls)
    sy = symb.Symb(m)
    with open(out, 'a') as f:
        for seed in seeds:
            t0 = time.time()
            word = symb.seed_free(m, seed.split())
            r = explore(sy, word, cap, maxd)
            tag = None
            if r['deep']:
                tag = 'cavity' if not r['deep_other'] else 'deep'
            verdict = 'cycle' if r['cycle'] else 'capped' if r['capped'] else tag or 'complete'
            ex = ','.join('%s+%s:%d' % (a, b, c) for (a, b), c in r['exits'].most_common(6))
            line = '%s\t%d\t%d\t%s\t%s\t%.0fs\tcut %d (cavity %d)' % (
                seed, r['nodes'], r['longest'], ex or '-', verdict, time.time() - t0, r['deep'], r['deep_cav'])
            print(line, flush=True)
            f.write(line + '\n')
            f.flush()
