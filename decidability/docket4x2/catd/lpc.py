"""A measure that pays for growth with a budget: is there, on the real visits over tail words of up to N
cells, a cell weight mu (x on top of the next j cells, '$' past the end), a budget c[q, r] (free sign)
bounding mu(out) - mu(in) of every visit q -> r, and a state term h[q], such that
  - c is inductive at every top cell: term(x', below') - term(x, below) + sum of the sub-visits' c <= c[q, r];
  - M(q, w) = mu(w) + h[q] falls by 1 from a visit to each sub-visit, the later ones bounded through c:
      h[q_i] + sum_{j<i} c[q_j, r_j] - h[q] - term(x, below) <= -1   (sub-visits on the blank word exempt)
  - visits on the blank word: mu(out) <= c[q, r].
If so, the abstract version (c checked on the table's cell processes rather than on real ones) is the
family to build; if not, no such measure exists at this window.
python3 lpc.py SPEC SIDE N j [TAILDFA R]   (env CK=1: c keyed by (q, r, top cell of the input))"""
import sys, os, itertools, collections
import numpy as np
from scipy.optimize import linprog
from vp import *

def main():
    spec, side, N, j = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    dfa = eval(sys.argv[5]) if len(sys.argv) > 5 else ((0, 1), (1, 1))
    R = set(eval(sys.argv[6])) if len(sys.argv) > 6 else {0, 1}
    CK = int(os.environ.get('CK', '0'))
    T, m, lent = mach(spec, side)
    def tcls(w):
        l = 0
        for x in reversed(w): l = dfa[l][x]
        return l
    var = {}
    def vid(k):
        if k not in var: var[k] = len(var)
        return var[k]
    def win(w):
        w = tuple(w[:j]); return w + (2,) * (j - len(w))
    def tkey(x, below): return ('t', x, win(below))
    def ckey(q, r, w): return ('c', q, r) + ((tuple(w[:CK]),) if CK else ())
    def mu(w):
        w = norm(w); d = collections.Counter()
        for i, x in enumerate(w): d[vid(tkey(x, w[i + 1:]))] += 1
        return d
    rows = []; rhs = []
    def add(d, b):
        d = {k: v for k, v in d.items() if v}
        rows.append(d); rhs.append(b)
    nv = 0
    for n in range(0, N + 1):
        for u in itertools.product((0, 1), repeat=n):
            if n and (u[-1] == 0 or tcls(u) not in R): continue
            for q in lent:
                r = visit(T, q, u, steps=50000, subs=True)
                if r[0] in ('E', '?'): continue
                nv += 1
                if n == 0:
                    if isinstance(r[0], int):
                        d = mu(r[1]); d[vid(ckey(q, r[0], ()))] -= 1; add(d, 0)
                    continue
                x, below = u[0], u[1:]
                acc = collections.Counter()
                ok = True
                for i, s in enumerate(r[2]):
                    qi, wi, ri, wo = s
                    if len(wi):
                        d = collections.Counter(acc); d[vid(('h', qi))] += 1; d[vid(('h', q))] -= 1
                        d[vid(tkey(x, below))] -= 1; add(d, -1)
                    if not isinstance(ri, int): ok = False; break
                    acc[vid(ckey(qi, ri, wi))] += 1
                if ok and isinstance(r[0], int):
                    out = r[1]; out = out + (0,) * max(0, 1 - len(out))
                    d = collections.Counter(acc); d[vid(tkey(out[0], norm(out[1:])))] += 1
                    d[vid(tkey(x, below))] -= 1; d[vid(ckey(q, r[0], u))] -= 1; add(d, 0)
    nvar = len(var)
    A = np.zeros((len(rows), nvar))
    for i, d in enumerate(rows):
        for k, c in d.items(): A[i, k] += c
    U = np.unique(np.hstack([A, np.array(rhs, float)[:, None]]), axis=0)
    A2, b2 = U[:, :-1], U[:, -1]
    inv = {v: k for k, v in var.items()}
    bnds = []
    for i in range(nvar):
        k = inv[i]
        if k[0] == 't': bnds.append((0, 0) if (k[1] == 0 and all(y == 2 for y in k[2])) else (0, 40))
        else: bnds.append((-40, 40))
    cost = np.array([1.0 if inv[i][0] == 't' else 0.0 for i in range(nvar)])
    res = linprog(cost, A_ub=A2, b_ub=b2, bounds=bnds, method='highs')
    print('visits', nv, 'vars', nvar, 'rows', len(b2), '->', 'FEASIBLE' if res.status == 0 else res.message[:50])
    if res.status == 0 and os.environ.get('SHOW'):
        for i in sorted(range(nvar), key=lambda i: str(inv[i])):
            if abs(res.x[i]) > 1e-9: print('  ', inv[i], round(res.x[i], 3))

if __name__ == '__main__':
    main()
