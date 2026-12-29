"""SAT census of converters of the front's stream (state 3 or 4), the source
lane's satconv.py encoding with two additions: the front's state is a
parameter, and `minper` excludes outputs invariant under P/q for a prime q
dividing gcd(n, a) (so a converter of a smaller period, E3 at n = 6 for
instance, is not a model).

Pattern invariant under P = n (32, -32) + a (3, 2); window of W + 1 cells
receding with P; left of it the exact stream; right of it one variable per
class of Z^2 / <(3, 2), P> (any stream of A-speed objects); Rule 110 on
every cell touching an unknown; the pass-through excluded.

python census:  fsat.py STATE W BUDGET WORKERS n:a0:a1 [n:a0:a1 ...] [--minper]
                [--train=dt,dx]
  --train: the input is an exact uniform train of single A's with gap vector
  (dt, dx) (right minus left) instead of the front; n then counts input A's
  per period, P = n (-dt, -dx) + a (3, 2).  E3's stream is --train=0,160.
(scratch venv python: python-sat)
"""
import os
import sys
import time
from math import gcd
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'source'))
import convlib as C                          # noqa: E402,F401  (paths)
import st                                    # noqa: E402
from satconv import Builder                  # noqa: E402

U = (32, -32)
_ROWS = {}


def stream_rows(state, T0, T, x_lo, x_hi):
    from chain import build_chain
    L = x_hi + 2 * (T0 + T) + 400
    row, pos = build_chain(state, 700, [], L)
    pad = T0 + T + 40
    s = '0' * pad + row + '0' * 20
    Wd = len(s)
    x = st.from_str(s)
    m = (1 << Wd) - 1
    rows = {}
    for t in range(T0 + T + 1):
        if t >= T0:
            rows[t - T0] = st.to_str(x, Wd)[pad + x_lo:pad + x_hi]
        x = st.step(x, m)
    return rows


def primes(n):
    out, d = [], 2
    while n > 1:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    return out


def xor_lit(b, a, c):
    if isinstance(a, bool) and isinstance(c, bool):
        return a != c
    y = b.new()
    if isinstance(a, bool):
        a, c = c, a
    if isinstance(c, bool):
        b.cl.append([-y, -a] if c else [-y, a])
        return y
    b.cl.append([-y, a, c])
    b.cl.append([-y, -a, -c])
    return y


def train_rows(w, T0, T, x_lo, x_hi):
    """Rows t = T0 .. T0 + T over [x_lo, x_hi) of an exact uniform train of
    single A's with gap vector w (right minus left), long enough to cover
    the window for the whole time."""
    from srclib import Field
    span = x_hi - x_lo + 2 * (T0 + T) + 400
    K = span // max(1, w[1] - (2 * w[0]) // 3) + 12
    # A_i at v_i = v0 + i w, the rightmost well right of x_hi at T0 + T
    v0 = (0, x_hi + T0 + T + 200 - (K - 1) * w[1])
    items = [('A', (v0[0] + i * w[0], v0[1] + i * w[1])) for i in range(K)]
    t0 = max(v[0] for _, v in items)
    f = Field(items, t0, margin=0)
    # trim: Field spans [first core - 0, last core + 0]; pad with ether via
    # instance cells is not needed if the window lies well inside
    rows = {}
    if f.t > T0:
        raise ValueError('train built after T0')
    f.run(T0 - f.t)
    for t in range(T + 1):
        st_ = f.string()
        rows[t] = st_[x_lo - f.x_lo:x_hi - f.x_lo]
        assert len(rows[t]) == x_hi - x_lo, 'window outside the train field'
        f.run(1)
    return rows


def build(state, N, A, W, T0=1500, minper=False, train=None):
    """state: front state (3 or 4); train: a gap vector w instead, for a
    stage fed by an exact uniform train (period per input A: -w)."""
    Uv = U if train is None else (-train[0], -train[1])
    T = N * Uv[0] + 3 * A
    X = N * Uv[1] + 2 * A
    assert X <= 0 and T > 0
    lam0 = 1000
    lam = [lam0 + (X * t) // T for t in range(T + 1)]
    x_lo = lam0 + X - 10
    x_hi = lam0 + W + 10
    if train is None:
        rows = stream_rows(state, T0, T, x_lo, x_hi)
    else:
        rows = train_rows(train, T0, T, x_lo, x_hi)

    def S(t, x):
        return rows[t][x - x_lo] == '1'
    for o in range(5, W + 5):
        assert S(T, lam[T] + o) == S(0, lam0 + o), 'stream not P-periodic'
    b = Builder()
    cvar = [[b.new() for o in range(W + 1)] for t in range(T)]
    basis = st.hnf([(3, 2), (T, X)])
    ovar = {}

    def O(t, x):
        k = st.reduce((t, x), basis)
        if k not in ovar:
            ovar[k] = b.new()
        return ovar[k]

    def val(t, x):
        if t == T:
            if lam[T] <= x <= lam[T] + W:
                return cvar[0][x - lam[T]]
            if x < lam[T]:
                return S(T, x)
            return O(T, x)
        if x < lam[t]:
            return S(t, x)
        if x <= lam[t] + W:
            return cvar[t][x - lam[t]]
        return O(t, x)
    for t in range(T):
        for x in range(lam[t + 1] - 3, lam[t + 1] + W + 4):
            y = val(t + 1, x)
            ins = [val(t, x - 1), val(t, x), val(t, x + 1)]
            if all(isinstance(a, bool) for a in ins + [y]):
                continue
            b.rule(y, *ins)
    (aa, bb), (_, cc) = basis
    for t in range(aa):
        for x in range(cc):
            b.rule(O(t + 1, x + 10 ** 6), O(t, x - 1 + 10 ** 6), O(t, x + 10 ** 6),
                   O(t, x + 1 + 10 ** 6))
    diff = []
    seen = set()
    for t in range(T):
        for x in range(lam[t] + W + 1, x_hi - 1):
            k = st.reduce((t, x), basis)
            if k in seen:
                continue
            seen.add(k)
            v = O(t, x)
            diff.append(-v if S(t, x) else v)
    b.cl.append(diff)
    if minper:
        for q in primes(gcd(N, A) if A else N):
            Pq = (T // q, X // q)
            lits = []
            for k in list(ovar):
                k2 = st.reduce((k[0] + Pq[0], k[1] + Pq[1]), basis)
                y = xor_lit(b, ovar[k], ovar[k2])
                if y is True:
                    lits = None
                    break
                if y is not False:
                    lits.append(y)
            if lits is not None:
                b.cl.append(lits)
    return b, cvar, ovar, basis, (T, X)


def one(args):
    state, N, A, W, budget, minper = args[:6]
    train = args[6] if len(args) > 6 else None
    import satrun
    from pysat.solvers import Solver
    t0 = time.time()
    try:
        b, cvar, ovar, basis, (T, X) = build(state, N, A, W, minper=minper, train=train)
    except AssertionError as e:
        return (state, N, A, 'skip', str(e), 0)
    s = Solver(name='cadical153', bootstrap_with=b.cl)
    s.conf_budget(budget)
    r = s.solve_limited()
    dt = round(time.time() - t0, 1)
    if r is None:
        return (state, N, A, 'unknown', '', dt)
    if not r:
        return (state, N, A, 'UNSAT', '', dt)
    model = set(l for l in s.get_model() if l > 0)
    outv = {k: (v in model) for k, v in ovar.items()}
    objs, arr, good = satrun.classify(outv, basis, T, X)
    win0 = ''.join('1' if cvar[0][o] in model else '0' for o in range(W + 1))
    return (state, N, A, 'SAT', '%s %s %s win %s' % (dict(objs), arr, 'GOOD' if good else '', win0), dt)


if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    minper = '--minper' in sys.argv
    train = None
    for a in sys.argv[1:]:
        if a.startswith('--train='):
            train = tuple(int(z) for z in a[8:].split(','))
    state, W, budget, workers = (int(a) for a in args[:4])
    jobs = []
    for spec in args[4:]:
        n, a0, a1 = (int(z) for z in spec.split(':'))
        jobs += [(state, n, a, W, budget, minper, train) for a in range(a0, a1 + 1)]
    with Pool(workers) as pool:
        for res in pool.imap_unordered(one, jobs):
            print(*res, flush=True)
