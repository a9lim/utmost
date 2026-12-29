"""SAT search for periodic objects in Cook's gun's A stream.

The pattern is invariant under P = b g + a (3, 2), g = (77, -20) (the gun's
period): the object is crossed by b gun A's per period and drifts a (3, 2)
per period relative to the gun's frame (a = 0: rides with the gun; 0 < a <
10 b: lab speed strictly between -20/77 and 0; a = 10 b: lab-stationary;
a < 0: catches the gun).  Cells (st conventions, x grows right):

  x <  lam(t)            the stream, exactly (a simulation of the gun, or
                         of the gun and a prefix payload of escorts)
  lam(t) <= x <= lam+W   free (the object's window), lam(t) = lam0 +
                         floor(X t / T)
  x >  lam(t) + W        the output: one variable per class of
                         Z^2 / <(3, 2), P>, so any stream of A-speed objects

Rule 110 holds at every cell whose inputs touch a free cell, and on every
output class.  A model is an exact periodic object; the pass-through is
excluded, and optionally (minper) any output invariant under a proper
divisor of the period.  This is the source lane's satconv.py with the gun's
stream in place of the front's.

python gunsat.py B A W [options]   (scratch venv python: python-sat)
  --pre j:gap,...   escorts in front of the window (stream = their output)
  --off N           window offset (cells right of the gun's stream start)
  --minper          output not invariant under P/q for any prime q | gcd(b, a)
  --sols N          solutions to enumerate (blocking on the output)
  --budget N        conflict budget per call (default unlimited)
  --nonzero         (unused: the output region is a stream, never empty)
"""
import argparse
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
sys.path.insert(0, os.path.join(HERE, '..', 'source'))
sys.path.insert(0, os.path.join(HERE, '..', 'program'))
import st                                   # noqa: E402

GUN = (77, -20)


def stream_rows(T0, T, x_lo, x_hi, pre=()):
    """Rows of the gun's stream for t = T0 .. T0 + T over absolute cells
    [x_lo, x_hi) (x = 0 is the gun's left edge at time 0; the gun moves
    (77, -20)), with escorts `pre` (j, gap) placed right of the gun."""
    import gunarr
    Ttot = T0 + T
    row, lead = gunarr.build(list(pre), Ttot + 10, lead=Ttot + 400,
                             tail=x_hi + 2 * Ttot + 400)
    pad = Ttot + 40
    s = '0' * pad + row + '0' * 20
    Wd = len(s)
    x = st.from_str(s)
    m = (1 << Wd) - 1
    base = pad + lead               # string index of absolute x = 0
    rows = {}
    for t in range(Ttot + 1):
        if t >= T0:
            rows[t - T0] = st.to_str(x, Wd)[base + x_lo:base + x_hi]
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
        args = [l, m, r]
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

    def xor_lit(self, a, b):
        """A literal implying a != b (one direction suffices for an OR)."""
        if isinstance(a, bool) and isinstance(b, bool):
            return True if a != b else False
        y = self.new()
        if isinstance(a, bool):
            a, b = b, a
        if isinstance(b, bool):
            self.cl.append([-y, -a] if b else [-y, a])
            return y
        self.cl.append([-y, a, b])
        self.cl.append([-y, -a, -b])
        return y


def primes(n):
    out, d = [], 2
    while n > 1:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    return out


def build(B, A, W, off=400, T0=None, pre=(), minper=False, verbose=True):
    T = B * GUN[0] + 3 * A
    X = B * GUN[1] + 2 * A
    assert T > 0
    T0 = T0 if T0 is not None else max(1500, 3 * off)
    # the gun's left edge at T0 is about -20 T0 / 77; the window starts
    # `off` cells to its right
    lam0 = int(-20 * T0 / 77) + off
    lam = [lam0 + (X * t) // T for t in range(T + 1)]
    assert lam[T] == lam0 + X
    x_lo = min(lam) - 10
    x_hi = max(lam) + W + 10 + abs(X)
    rows = stream_rows(T0, T, x_lo, x_hi, pre)

    def S(t, x):
        return rows[t][x - x_lo] == '1'
    for o in range(-5, W + 5):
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
        for x in range(min(lam[t], lam[t + 1]) - 3, max(lam[t], lam[t + 1]) + W + 4):
            y = val(t + 1, x)
            ins = [val(t, x - 1), val(t, x), val(t, x + 1)]
            if all(isinstance(a, bool) for a in ins + [y]):
                if F(*[int(z) for z in ins]) != int(y):
                    raise ValueError('stream violates the rule at %d %d' % (t, x))
                continue
            b.rule(y, *ins)
    (aa, bb), (_, cc) = basis
    for t in range(aa):
        for x in range(cc):
            b.rule(O(t + 1, x + 10 ** 6), O(t, x - 1 + 10 ** 6), O(t, x + 10 ** 6),
                   O(t, x + 1 + 10 ** 6))
    # exclude the pass-through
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
    assert len(seen) == aa * cc, (len(seen), aa * cc)
    b.cl.append(diff)
    if minper:
        from math import gcd
        for q in primes(gcd(B, A) if A else B):
            Pq = (T // q, X // q)
            lits = []
            for k in list(ovar):
                k2 = st.reduce((k[0] + Pq[0], k[1] + Pq[1]), basis)
                y = b.xor_lit(ovar[k], ovar[k2])
                if y is True:
                    lits = None
                    break
                if y is not False:
                    lits.append(y)
            if lits is not None:
                b.cl.append(lits)
    if verbose:
        print('B', B, 'A', A, 'T', T, 'X', X, 'v', round(X / T, 4), 'W', W,
              'vars', b.n, 'clauses', len(b.cl), 'output classes', aa * cc,
              flush=True)
    return b, cvar, ovar, basis, dict(T=T, X=X, lam=lam, S=S, x_lo=x_lo,
                                       x_hi=x_hi, T0=T0, lam0=lam0, W=W,
                                       pre=pre, B=B, A=A)


def out_string(ovar, model, basis, n, t=0, x0=10 ** 6):
    return ''.join('1' if ovar[st.reduce((t, x), basis)] in model else '0'
                   for x in range(x0, x0 + n))


def solve(B, A, W, off=400, pre=(), minper=False, sols=1, budget=None, quiet=False,
          solver='cadical153'):
    from pysat.solvers import Solver
    t0 = time.time()
    b, cvar, ovar, basis, info = build(B, A, W, off, pre=pre, minper=minper, verbose=not quiet)
    s = Solver(name=solver, bootstrap_with=b.cl)
    found = []
    status = 'cap'
    for i in range(sols):
        if budget:
            s.conf_budget(budget)
            ok = s.solve_limited()
        else:
            ok = s.solve()
        if ok is None:
            status = 'budget'
            break
        if not ok:
            status = 'UNSAT'
            break
        model = set(l for l in s.get_model() if l > 0)
        win = [''.join('1' if cvar[t][o] in model else '0' for o in range(W + 1))
               for t in range(info['T'])]
        outv = {k: (v in model) for k, v in ovar.items()}
        found.append((win, outv))
        if not quiet:
            print('SOL', i + 1, round(time.time() - t0, 1), 's  window t=0:', win[0], flush=True)
        s.add_clause([-v if v in model else v for v in ovar.values()])
    if not quiet:
        print('status', status, 'after', len(found), 'solutions', round(time.time() - t0, 1), 's', flush=True)
    return found, info, basis, status


def embed(info, basis, win0, outv, R=1200):
    """The row at time T0 with the window and R output cells written in,
    cut after the output; returns (string, index of absolute x = 0, T0)."""
    import gunarr
    T0, lam0, W = info['T0'], info['lam0'], info['W']
    row, lead = gunarr.build(list(info["pre"]), T0 + 10, lead=T0 + 400,
                             tail=lam0 + W + R + 2 * T0 + 400)
    pad = T0 + 40
    s = '0' * pad + row
    x = st.from_str(s)
    m = (1 << len(s)) - 1
    for t in range(T0):
        x = st.step(x, m)
    cur = list(st.to_str(x, len(s)))
    base = pad + lead
    for o in range(W + 1):
        cur[base + lam0 + o] = win0[o]
    for xx in range(lam0 + W + 1, lam0 + W + R):
        cur[base + xx] = '1' if outv[st.reduce((0, xx), basis)] else '0'
    end = base + lam0 + W + R - 1
    while cur[end] != '1':
        end -= 1
    return ''.join(cur[:end + 1]), base, T0


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('B', type=int)
    ap.add_argument('A', type=int)
    ap.add_argument('W', type=int)
    ap.add_argument('--pre', default='')
    ap.add_argument('--off', type=int, default=400)
    ap.add_argument('--minper', action='store_true')
    ap.add_argument('--sols', type=int, default=1)
    ap.add_argument('--budget', type=int, default=0)
    ap.add_argument('--solver', default='cadical153')
    a = ap.parse_args()
    pre = [tuple(int(z) for z in p.split(':')) for p in a.pre.split(',') if p]
    found, info, basis, status = solve(a.B, a.A, a.W, a.off, pre, a.minper, a.sols, a.budget or None,
                                      solver=a.solver)
    from srclib import identify_str, a_gaps
    for win, outv in found:
        d = 214 * a.B
        s = out_string({k: k for k in outv}, {k for k, v in outv.items() if v}, basis, 3 * d)
        ids = identify_str(s, 0, 0, 30, len(s) - 30)
        print('  output objects:', ' '.join(n for n, v, ab in ids))
        print('  gap classes   :', a_gaps(ids))
