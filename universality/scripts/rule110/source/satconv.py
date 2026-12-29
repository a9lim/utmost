"""SAT search for a periodic converter (or pure absorber) in the front's
state-3 stream.

The pattern is invariant under P = n u + a (3, 2), u = (32, -32) (the
stream's lattice): the converter eats n stream objects per period and moves
X = P_x cells per T = P_t steps.  Cells (st conventions: x grows right):

  x <  lam(t)            the stream, exactly (a simulation of the front)
  lam(t) <= x <= lam+W   free (the converter's window), lam(t) =
                         lam0 + floor(X t / T)
  x >  lam(t) + W        the output: free, but invariant under (3, 2) and
                         P, so one variable per class of Z^2 / <(3,2), P>;
                         a (3,2)-invariant pattern is ether plus A-family
                         objects, i.e. a stream of A's and A^n's.

Rule 110 holds at every cell whose inputs touch a free cell, and on every
output class.  A model is an exact converter: the whole diagram satisfies
the rule.  The pass-through (output = the input stream) is excluded.

python satconv.py N A W [lam_off] [maxsols] [timeout_s]
(run with the scratch venv's python: python-sat)
"""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
sys.path.insert(0, os.path.join(HERE, '..', 'left'))
import st                                   # noqa: E402

U = (32, -32)


def stream_rows(T0, T, x_lo, x_hi):
    """Rows of the state-3 stream for t = T0 .. T0 + T over [x_lo, x_hi)
    (absolute cells of the row built by chain.build_chain, front at 0)."""
    from chain import build_chain
    L = x_hi + 2 * (T0 + T) + 400
    row, pos = build_chain(3, 700, [], L)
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


def F(l, c, r):
    return (c & (1 - l)) | (c ^ r)


class Builder:
    def __init__(self):
        self.n = 0
        self.cl = []

    def new(self):
        self.n += 1
        return self.n

    def rule(self, y, l, m, r):
        """y <-> F(l, m, r); each arg an int var (+) or a bool constant."""
        args = [l, m, r]
        consts = [a for a in args if isinstance(a, bool)]
        # enumerate all 8 input combos; for each, clause: not(inputs) or y==F
        for bits in range(8):
            ins = [(bits >> 2) & 1, (bits >> 1) & 1, bits & 1]
            clause = []
            ok = True
            for a, b in zip(args, ins):
                if isinstance(a, bool):
                    if int(a) != b:
                        ok = False
                        break
                else:
                    clause.append(-a if b else a)
            if not ok:
                continue
            out = F(*ins)
            if isinstance(y, bool):
                if int(y) == out:
                    continue
                if not clause:
                    raise ValueError('constant contradiction')
                self.cl.append(clause)
            else:
                self.cl.append(clause + [y if out else -y])


def build(N, A, W, lam_off=0, T0=1500, verbose=True, touch=0, nonzero=False):
    """touch > 0: the converter differs from the stream somewhere in the
    first `touch` cells of the window (no loss: its (3, 2) translates step
    2 to 5 cells across the window).  nonzero: the output is not all 0."""
    T = N * U[0] + 3 * A
    X = N * U[1] + 2 * A
    assert X <= 0 and T > 0
    lam0 = 1000 + lam_off
    lam = [lam0 + (X * t) // T for t in range(T + 1)]
    assert lam[T] == lam0 + X
    x_lo = lam0 + X - 10
    x_hi = lam0 + W + 10
    rows = stream_rows(T0, T, x_lo, x_hi)

    def S(t, x):
        return rows[t][x - x_lo] == '1'
    # sanity: the stream is P-periodic over the window
    for o in range(5, W + 5):
        assert S(T, lam[T] + o) == S(0, lam0 + o), 'stream not P-periodic'
    b = Builder()
    cvar = [[b.new() for o in range(W + 1)] for t in range(T)]
    basis = st.hnf([(3, 2), (T, X)])
    ncls = basis[0][0] * basis[1][1]
    ovar = {}

    def O(t, x):
        k = st.reduce((t, x), basis)
        if k not in ovar:
            ovar[k] = b.new()
        return ovar[k]

    def val(t, x):
        tt = t
        if tt == T:
            # identify (T, x) with (0, x - X)
            if lam[T] <= x <= lam[T] + W:
                return cvar[0][x - lam[T]]
            if x < lam[T]:
                return S(T, x)
            return O(T, x)
        if x < lam[tt]:
            return S(tt, x)
        if x <= lam[tt] + W:
            return cvar[tt][x - lam[tt]]
        return O(tt, x)
    for t in range(T):
        for x in range(lam[t + 1] - 3, lam[t + 1] + W + 4):
            y = val(t + 1, x)
            ins = [val(t, x - 1), val(t, x), val(t, x + 1)]
            if all(isinstance(a, bool) for a in ins + [y]):
                continue
            b.rule(y, *ins)
    # output classes: rule on one representative per class
    (aa, bb), (_, cc) = basis
    for t in range(aa):
        for x in range(cc):
            # representative cell (t, x) far right; its inputs are O too
            b.rule(O(t + 1, x + 10 ** 6), O(t, x - 1 + 10 ** 6), O(t, x + 10 ** 6),
                   O(t, x + 1 + 10 ** 6))
    # exclude the pass-through: some output class differs from the stream
    # (the stream's own value on that class, read from the simulation where
    # the class has a representative right of the window)
    diff = []
    seen = set()
    for t in range(T):
        for x in range(lam[t] + W + 1, x_hi - 1):
            k = st.reduce((t, x), basis)
            if k in seen:
                continue
            seen.add(k)
            v = ovar.get(k) or O(t, x)
            diff.append(-v if S(t, x) else v)
    b.cl.append(diff)
    if touch:
        b.cl.append([(-cvar[t][o] if S(t, lam[t] + o) else cvar[t][o])
                     for t in range(T) for o in range(touch)])
    if nonzero:
        b.cl.append(list(ovar.values()))
    if verbose:
        print('T', T, 'X', X, 'v', round(X / T, 4), 'W', W, 'vars', b.n,
              'clauses', len(b.cl), 'output classes', ncls, 'seen', len(seen), flush=True)
    return b, cvar, ovar, basis, (T, X, lam, S, x_lo, x_hi)


def solve(N, A, W, lam_off=0, maxsols=3, timeout=600):
    from pysat.solvers import Solver
    b, cvar, ovar, basis, info = build(N, A, W, lam_off)
    T, X, lam, S, x_lo, x_hi = info
    s = Solver(name='cadical153', bootstrap_with=b.cl)
    sols = []
    t0 = time.time()
    while len(sols) < maxsols:
        ok = s.solve()
        if not ok:
            print('UNSAT after', len(sols), 'solutions', round(time.time() - t0, 1), 's', flush=True)
            break
        model = set(l for l in s.get_model() if l > 0)
        win0 = ''.join('1' if cvar[0][o] in model else '0' for o in range(W + 1))
        outv = {k: (v in model) for k, v in ovar.items()}
        sols.append((win0, outv))
        print('SOL', len(sols), round(time.time() - t0, 1), 's  window t=0:', win0, flush=True)
        # block this window (all times)
        s.add_clause([-v if v in model else v for row in cvar for v in row])
    return sols, info, basis


if __name__ == '__main__':
    N, A, W = (int(a) for a in sys.argv[1:4])
    lam_off = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    maxsols = int(sys.argv[5]) if len(sys.argv) > 5 else 3
    solve(N, A, W, lam_off, maxsols)


def verify(N, A, W, win0, outv, lam_off=0, T0=1500, R=1500, run=4000):
    """Embed a solution in the real stream at time T0 and run it: output
    gliders right of the converter after `run` steps, and whether the
    converter's window repeats under P."""
    from chain import build_chain
    from srclib import identify_str, a_gaps
    T = N * U[0] + 3 * A
    X = N * U[1] + 2 * A
    lam0 = 1000 + lam_off
    basis = st.hnf([(3, 2), (T, X)])
    L = lam0 + W + R + 2 * (T0 + run) + 400
    row, pos = build_chain(3, 700, [], L)
    pad = T0 + run + 40
    s = '0' * pad + row
    x = st.from_str(s)
    m = (1 << len(s)) - 1
    for t in range(T0):
        x = st.step(x, m)
    cur = list(st.to_str(x, len(s)))
    for o in range(W + 1):
        cur[pad + lam0 + o] = win0[o]
    for xx in range(lam0 + W + 1, lam0 + W + R):
        k = st.reduce((0, xx), basis)
        cur[pad + xx] = '1' if outv[k] else '0'
    # cut: the row ends at the last 1 before lam0 + W + R
    end = pad + lam0 + W + R - 1          # inside the region just written
    while cur[end] != '1':
        end -= 1
    cur = cur[:end + 1]
    s2 = ''.join(cur)
    x = st.from_str(s2)
    m = (1 << len(s2)) - 1
    snaps = {}
    for t in range(run + 1):
        if t in (0, T, 2 * T, run):
            snaps[t] = st.to_str(x, len(s2))
        x = st.step(x, m)
    w0 = snaps[0][pad + lam0:pad + lam0 + W + 1]
    wT = snaps[T][pad + lam0 + X:pad + lam0 + X + W + 1]
    w2 = snaps[2 * T][pad + lam0 + 2 * X:pad + lam0 + 2 * X + W + 1]
    ids = identify_str(snaps[run], run, -pad, pad + lam0 - 600, len(s2) - 60)
    return w0 == wT, w0 == w2, ids
