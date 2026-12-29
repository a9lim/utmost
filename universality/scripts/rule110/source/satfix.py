"""Converters of the front's stream with a prescribed output: satconv's
encoding with the output classes fixed by assumptions to a stream of single
A's with a given necklace.

For P = n (32, -32) + a (3, 2) a run of single A's per P has gaps (left to
right) with gamma = 2 dt - 3 dx = -D_i, D_i = 74 - 14 k_i (mod 84) and
sum D_i = 160 n.  The word is fixed by the D_i and the first A's gamma, c1;
up to the converter's own translations (the stream's lattice) c1 matters
mod 160 only, given a window at least 5 cells wider than the converter.

python satfix.py N A0 A1 W NECK [lam_off] [Dmin] [budget] [astep]
NECK: classes in arrival order, e.g. 4,4 or 0,0,5.
"""
import os
import sys
import time
from itertools import product
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import satconv                       # noqa: E402
from satconv import st               # noqa: E402


def gap_tuples(n, neck_lr, Dmin):
    """All (D_1..D_m) (left to right) with the congruences, D_i >= Dmin,
    sum 160 n."""
    base = [(74 - 14 * k) % 84 for k in neck_lr]
    tot = 160 * n
    rest = tot - sum(base)
    assert rest % 84 == 0, 'necklace not allowed for this n'
    q = rest // 84
    m = len(base)
    out = []
    def rec(i, left, acc):
        if i == m - 1:
            acc2 = acc + [base[i] + 84 * left]
            if all(d >= Dmin for d in acc2):
                out.append(tuple(acc2))
            return
        for e in range(left + 1):
            rec(i + 1, left - e, acc + [base[i] + 84 * e])
    rec(0, q, [])
    return out


def wvec_gamma(D):
    """A translation w with 2 dt - 3 dx = -D, dt in 0..2."""
    g = -D
    dt = (2 * g) % 3
    dx = (2 * dt - g) // 3
    assert 2 * dt - 3 * dx == g
    return (dt, dx)


def target(Ds, c1, basis, T, X, ovar):
    """Assumption literals for the output word: A's at gamma c1, c1 - D1, ..."""
    # an A instance with gamma(v) = c1: v = (0, 0) shifted by c1 (-1, -1)
    v = (-c1, -c1)
    vs = []
    d = abs(3 * X - 2 * T)
    reps = 3 * (1 + 3 * (len(Ds) and max(1, 2000 // d)))
    for r in range(reps):
        for D in Ds:
            vs.append(v)
            w = wvec_gamma(D)
            v = (v[0] + w[0], v[1] + w[1])
    items = [('A', u) for u in vs]
    val = {}
    for t in range(3):
        f = st.Field(items, t, margin=40)
        s = f.string()
        mid0 = f.x_lo + len(s) // 4
        for x in range(mid0, mid0 + d + 40):
            k = st.reduce((t, x), basis)
            b = s[x - f.x_lo] == '1'
            if k in val and val[k] != b:
                raise AssertionError('target word inconsistent')
            val[k] = b
    lits = []
    for k, var in ovar.items():
        if k not in val:
            raise AssertionError('class not covered')
        lits.append(var if val[k] else -var)
    return lits


def run(N, A, W, neck, lam_off=0, Dmin=60, budget=20000, verify=True):
    from pysat.solvers import Solver
    b, cvar, ovar, basis, info = satconv.build(N, A, W, lam_off, verbose=False)
    T, X = info[0], info[1]
    s = Solver(name='cadical153', bootstrap_with=b.cl)
    neck_lr = list(neck)[::-1]
    tuples = gap_tuples(N, neck_lr, Dmin)
    t0 = time.time()
    cnt = {'sat': 0, 'unsat': 0, 'unk': 0}
    hits = []
    for Ds in tuples:
        for c1 in range(160):
            lits = target(Ds, c1, basis, T, X, ovar)
            s.conf_budget(budget)
            r = s.solve_limited(assumptions=lits)
            if r is None:
                cnt['unk'] += 1
            elif r:
                cnt['sat'] += 1
                model = set(l for l in s.get_model() if l > 0)
                win0 = ''.join('1' if cvar[0][o] in model else '0' for o in range(W + 1))
                print('HIT n', N, 'a', A, 'W', W, 'off', lam_off, 'D', Ds, 'c1', c1, 'win', win0, flush=True)
                hits.append((Ds, c1, win0))
            else:
                cnt['unsat'] += 1
    print('n', N, 'a', A, 'T', T, 'X', X, 'W', W, 'off', lam_off, 'neck', neck,
          'tuples', len(tuples), cnt, round(time.time() - t0, 1), 's', flush=True)
    return hits


if __name__ == '__main__':
    N, A0, A1, W = (int(a) for a in sys.argv[1:5])
    neck = tuple(int(c) for c in sys.argv[5].split(','))
    off = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    Dmin = int(sys.argv[7]) if len(sys.argv) > 7 else 60
    budget = int(sys.argv[8]) if len(sys.argv) > 8 else 20000
    astep = int(sys.argv[9]) if len(sys.argv) > 9 else 1
    for A in range(A0, A1 + 1, astep):
        run(N, A, W, neck, off, Dmin, budget)
