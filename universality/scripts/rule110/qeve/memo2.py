"""memo.py with the objects that can never meet anything again stripped,
and nodes keyed by what is left.

Speeds in the model lie in [-1/2, 2/3]: the B family is the fastest left,
the A family the fastest right.  A B-family object with nothing on its
left is never caught, and an A-family object with nothing on its right
never catches anything, so neither takes part in another event; they are
removed (repeatedly) from both ends.  Then the parameters only they read
no longer matter, so a node is keyed by the image of its coset: the set of
world-line tuples of the remaining objects, w -> (c_i + A_i w)_i, a coset
of the lattice M Z^k in Z^(2m), put in column Hermite form with a reduced
representative, and the search goes on in the coordinates of that basis.
Nodes that differ only in where stripped debris went become one.

    python3 -I memo2.py CAP MAXD OUT.tsv 'W1 W2 W3' ... -- BASE.pkl COMP.pkl ...
    python3 -I memo2.py CAP MAXD OUT.tsv @capped SWEEP.tsv -- BASE.pkl ...
"""
import os
import sys
import time
from collections import Counter
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'finite'))
sys.path.insert(0, HERE)
import wl                     # noqa: E402
import symb                   # noqa: E402
from memo import CAV, TAIL    # noqa: E402

sys.setrecursionlimit(100000)
VMIN, VMAX = Fraction(-1, 2), Fraction(2, 3)


def hnf_image(M, C):
    """Lattice spanned by the columns of the n x k integer matrix M (rows
    given): its column Hermite form H (n x r, pivots strictly descending
    down the rows, entries left of a pivot reduced mod it) and C reduced
    mod that lattice.  Unique for the coset C + M Z^k."""
    n = len(M)
    k = len(M[0]) if n else 0
    cols = [[M[i][j] for i in range(n)] for j in range(k)]
    H = []
    piv = []
    for r in range(n):
        nz = [c for c in cols if c[r] != 0]
        if not nz:
            continue
        rest = [c for c in cols if c[r] == 0]
        while len(nz) > 1:
            nz.sort(key=lambda c: abs(c[r]))
            p = nz[0]
            new = [p]
            for c in nz[1:]:
                q = c[r] // p[r]
                c2 = [a - q * b for a, b in zip(c, p)]
                if c2[r] != 0:
                    new.append(c2)
                elif any(c2):
                    rest.append(c2)
            nz = new
        p = nz[0]
        if p[r] < 0:
            p = [-a for a in p]
        H.append(p)
        piv.append(r)
        cols = rest
    # reduce earlier columns' entries at each later pivot row
    for j in range(len(H)):
        r = piv[j]
        for i in range(j):
            q = H[i][r] // H[j][r]
            if q:
                H[i] = [a - q * b for a, b in zip(H[i], H[j])]
    C = list(C)
    for j in range(len(H)):
        r = piv[j]
        q = C[r] // H[j][r]
        if q:
            C = [a - q * b for a, b in zip(C, H[j])]
    Hrows = tuple(tuple(H[j][i] for j in range(len(H))) for i in range(n))
    return Hrows, tuple(C)


def strip(m, objs):
    i, j = 0, len(objs)
    while True:
        moved = False
        if i < j and m.vel(objs[i].n) == VMIN:
            i += 1
            moved = True
        if i < j and m.vel(objs[j - 1].n) == VMAX:
            j -= 1
            moved = True
        if not moved:
            return objs[i:j]


def canon(m, objs):
    objs = strip(m, objs)
    if not objs:
        return [], ('',)
    M = [row for o in objs for row in o.A]
    C = [x for o in objs for x in o.c]
    H, C2 = hnf_image(M, C)
    r = len(H[0]) if H and H[0] else 0
    new = []
    for i, o in enumerate(objs):
        A = (H[2 * i], H[2 * i + 1]) if r else ((0,), (0,))
        new.append(symb.Obj(o.n, (C2[2 * i], C2[2 * i + 1]), A))
    key = (tuple(o.n for o in objs), H, C2)
    return new, key


def explore(sy, word, cap, maxd):
    m = sy.m
    longest = {}
    stats = dict(nodes=0, capped=False, cycle=False, deep=0, deep_cav=0, deep_other=0,
                 other_path=None, exits=Counter())
    path = []

    def go(w, key, d):
        if key in longest:
            if longest[key] is None:
                stats['cycle'] = True
                return 0
            return longest[key]
        stats['nodes'] += 1
        if stats['nodes'] > cap:
            stats['capped'] = True
            return 0
        path[d:] = [' '.join(o.n for o in w)]
        if d >= maxd:
            stats['deep'] += 1
            tail = path[max(0, d - TAIL + 1):d + 1]
            if len(tail) == TAIL and all(any(c in wd for c in CAV) for wd in tail):
                stats['deep_cav'] += 1
            else:
                stats['deep_other'] += 1
                stats['other_path'] = stats['other_path'] or list(path[:d + 1])
            return 0
        longest[key] = None
        best = 0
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
                w3, k3 = canon(m, w2[:i] + prods + w2[i + 2:])
                best = max(best, 1 + go(w3, k3, d + 1))
                if stats['capped']:
                    return best
        longest[key] = best
        return best

    w0, k0 = canon(m, list(word))
    stats['longest'] = go(w0, k0, 0)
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
            r = explore(sy, symb.seed_free(m, seed.split()), cap, maxd)
            verdict = 'cycle' if r['cycle'] else 'capped' if r['capped'] else \
                ('cavity' if not r['deep_other'] else 'deep') if r['deep'] else 'complete'
            ex = ','.join('%s+%s:%d' % (a, b, c) for (a, b), c in r['exits'].most_common(6))
            line = '%s\t%d\t%d\t%s\t%s\t%.0fs\tcut %d (cavity %d)' % (
                seed, r['nodes'], r['longest'], ex or '-', verdict, time.time() - t0, r['deep'], r['deep_cav'])
            print(line, flush=True)
            f.write(line + '\n')
            f.flush()
            if r['other_path'] and os.environ.get('SHOW'):
                for t, wd in enumerate(r['other_path']):
                    print('   %3d  %s' % (t, wd))
