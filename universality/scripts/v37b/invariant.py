"""v37b-mean2.md section 5: at mean 2 with one cycle rate, Psi has an invariant.

Stream coordinates (x, u), u = x - y, Psi(x, u) = (x + u' + S0 - 1, u'),
u' = u + f(x).  If every cycle of Psi mod P has the same mean kick c = K/T
(c != 0), then

    H(x, u) = (u + beta_z)^2 - 2 c x + eps_z,    z = (x mod P, u mod P),

with beta, eps constants on the torus, is exactly invariant:
beta_{z'} = beta_z + c - f(z), eps_{z'} = eps_z - 2 c beta_z - c^2
+ 2 c (f(z) + S0 - 1) around each cycle (one free eps per cycle).
`invariant` builds it, `check` tests H(Psi p) = H(p), and `boundary` prints
H of the top cell under the path and the bottom cell over it, column by
column, for a long run.

    python3 invariant.py check
    python3 invariant.py QS WORD P0 TAIL NGROUPS
"""
import os
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from region import make_Q  # noqa: E402
from torus import torus  # noqa: E402
from stream import run  # noqa: E402


def invariant(qs, p0, X0, S0):
    P = len(qs)
    Q = make_Q(qs, p0)

    def f(x):
        return Q(x) - 2 * x + X0 - S0 + 1
    cycles, cyc = torus(qs, p0, X0, S0)
    rates = set(F(K, T) for T, K, _ in cycles)
    if len(rates) != 1:
        return None
    c = rates.pop()
    if c == 0:
        return None
    beta, eps = {}, {}
    for T, K, path in cycles:
        z = path[0]
        # c_T(z): x gain over one lap beyond T*u
        x, u = z
        for _ in range(T):
            u = u + f(x)
            x = x + u + S0 - 1
        cT = x - z[0] - T * z[1]     # x gain over one lap, beyond T * u
        b, e = F(cT, T) - F(K, 2), F(0)
        for z in path:
            beta[z], eps[z] = b, e
            fz = f(z[0])
            b, e = b + c - fz, e - 2 * c * b - c * c + 2 * c * (fz + S0 - 1)
        assert (b, e) == (beta[path[0]], eps[path[0]]), 'not closed'
    P_ = P

    def H(x, u):
        z = (x % P_, u % P_)
        return (u + beta[z]) ** 2 - 2 * c * x + eps[z]
    return c, H, f


def check(trials=300, seed=7):
    rng = random.Random(seed)
    n = done = 0
    while done < trials:
        P = rng.choice((2, 4, 8))
        qs = [rng.randint(0, 6) for _ in range(P)]
        if sum(qs) != 2 * P:
            continue
        X0, S0, p0 = rng.randint(1, 20), rng.randint(0, 20), rng.randrange(P)
        r = invariant(qs, p0, X0, S0)
        if r is None:
            continue
        c, H, f = r
        done += 1
        for _ in range(50):
            x, u = rng.randint(-500, 500), rng.randint(-500, 500)
            u2 = u + f(x)
            x2 = x + u2 + S0 - 1
            assert H(x2, u2) == H(x, u), (qs, p0, X0, S0, x, u)
            n += 1
    print('H(Psi p) = H(p) at', n, 'points of', trials, 'one-rate sectors')


def boundary(qs, groups, tail, p0, ngroups):
    X0, S0 = len(groups), sum(groups) + tail
    r = invariant(qs, p0, X0, S0)
    if r is None:
        print('cycle rates differ (or c = 0)')
        return
    c, H, f = r
    a, b, end = run(qs, groups, tail, p0, ngroups)
    # columns whose a is final: m with every D(k) < m read, i.e. m <= D(len(b))
    D = X0 + sum(b)
    A = [0]
    for x in a:
        A.append(A[-1] + x)
    top = max(1, min(len(A) - 1, D))
    print('c =', c, 'end', end, 'final columns', top)
    blocks = 8
    for k in range(blocks):
        lo, hi = 1 + (top - 1) * k // blocks, 1 + (top - 1) * (k + 1) // blocks
        hin = [H(x, x - (A[x] - 1)) for x in range(lo, hi)]     # top cell under the path
        hout = [H(x, x - A[x]) for x in range(lo, hi)]          # bottom cell over it
        print('  x %7d..%7d   H(top in) %s..%s   H(bottom out) %s..%s   distinct in/out %d/%d' % (
            lo, hi, min(hin), max(hin), min(hout), max(hout), len(set(hin)), len(set(hout))))


if __name__ == '__main__':
    if sys.argv[1] == 'check':
        check()
    else:
        qs = [int(t) for t in sys.argv[1].split(',')]
        groups = [int(t) for t in sys.argv[2].split(',')]
        boundary(qs, groups, int(sys.argv[4]), int(sys.argv[3]), int(sys.argv[5]))


def exceptions(qs, groups, tail, p0, ngroups, width=6):
    """Cells within `width` of the path whose membership is not sign(H) > 0.
    Returns c, the H values of the exceptional cells (in with H <= 0, out with
    H > 0), and the number of cells looked at."""
    X0, S0 = len(groups), sum(groups) + tail
    r = invariant(qs, p0, X0, S0)
    if r is None:
        return None
    c, H, f = r
    a, b, end = run(qs, groups, tail, p0, ngroups)
    D = X0 + sum(b)
    A = [0]
    for x in a:
        A.append(A[-1] + x)
    top = max(1, min(len(A) - 1, D))
    ex_in, ex_out, n = {}, {}, 0
    for x in range(1, top + 1):
        for y in range(A[x] - width, A[x] + width):
            h = H(x, x - y)
            n += 1
            if y < A[x] and h <= 0:
                ex_in[h] = ex_in.get(h, 0) + 1
            elif y >= A[x] and h > 0:
                ex_out[h] = ex_out.get(h, 0) + 1
    return c, end, ex_in, ex_out, n, top


def orbit_key(qs, p0, X0, S0, x, u):
    """(cycle, H, u mod K at the cycle's first torus point): one key per orbit."""
    c, H, f = invariant(qs, p0, X0, S0)
    cycles, cyc = torus(qs, p0, X0, S0)
    P = len(qs)
    i = cyc[(x % P, u % P)]
    T, K, path = cycles[i]
    h = H(x, u)
    # step forward until the torus point is path[0]
    while (x % P, u % P) != path[0]:
        u = u + f(x)
        x = x + u + S0 - 1
    return i, h, u % abs(K)


def exc_orbits(qs, groups, tail, p0, ngroups, width=6):
    X0, S0 = len(groups), sum(groups) + tail
    c, H, f = invariant(qs, p0, X0, S0)
    a, b, end = run(qs, groups, tail, p0, ngroups)
    D = X0 + sum(b)
    A = [0]
    for x in a:
        A.append(A[-1] + x)
    top = max(1, min(len(A) - 1, D))
    keys = {}
    for x in range(1, top + 1):
        for y in range(A[x] - width, A[x] + width):
            h = H(x, x - y)
            inside = y < A[x]
            if inside != (h > 0):
                k = orbit_key(qs, p0, X0, S0, x, x - y)
                keys[k] = 'in' if inside else 'out'
    return keys, top
