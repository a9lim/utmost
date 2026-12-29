"""v37b-mean2.md section 3: the stream is the orbit of a region under one bijection.

Stream coordinates: the m-th t of the stream is the point (m, A(m)), A(m) the s
before it.  R = {(x, y) : x >= 1, y < A(x)} is the region under the stream
path.  With Psi(x, y) = (X0 + Q(x) - y, S0 + x - 1), Q the prefix sum of the
program from p0, Psi maps column x of R onto row S0 + x - 1 of R, so

    R = L + Psi(L) + Psi^2(L) + ...   (disjoint),
    L = R ∩ {y < S0} = {1 <= x <= X0, y < A0(x)} ∪ {x > X0, y < S0}.

So (X, Y) lies under the path iff its backward Psi-orbit, followed until it
drops below height S0, lands in L.  `member` is that test; `check` compares it
with the simulated stream (any mean) on every point of a box.
"""
import random
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stream import run  # noqa: E402


def make_Q(qs, p0):
    P = len(qs)
    s = sum(qs)
    pre = [0]
    for i in range(P):
        pre.append(pre[-1] + qs[(p0 + i) % P])

    def Q(x):           # sum of the entries of groups 1..x
        k, r = divmod(x, P)
        return k * s + pre[r]
    return Q


def member(X, Y, X0, S0, A0, Q, maxit=400, nread=None):
    """A0[x] for x = 1..X0 (index 0 unused): s before the x-th t of the initial word.
    With nread, None if the orbit needs a group the run never read."""
    it = 0
    while Y >= S0:
        x = Y - S0 + 1
        if nread is not None and x > nread:
            return None
        y = X0 + Q(x) - X
        X, Y = x, y
        it += 1
        if it > maxit:
            return False    # an orbit under R descends within the number of generations
    if X < 1:
        return False
    if X > X0:
        return True
    return Y < A0[X]


def check(trials=400, seed=5, ngroups=300):
    rng = random.Random(seed)
    pts = 0
    for _ in range(trials):
        P = rng.choice((1, 2, 3, 4, 5, 8))
        qs = [rng.randint(0, 5) for _ in range(P)]
        X0 = rng.randint(1, 8)
        groups = [rng.randint(0, 3) for _ in range(X0)]
        tail = rng.randint(0, 3)
        p0 = rng.randrange(P)
        a, b, end = run(qs, groups, tail, p0, ngroups)
        S0 = sum(groups) + tail
        Q = make_Q(qs, p0)
        A0 = [0]
        acc = 0
        for g in groups:
            acc += g
            A0.append(acc)
        # A(m) for the groups the stream has (a[0] is group 1)
        A = [0]
        acc = 0
        for x in a:
            acc += x
            A.append(acc)
        # groups whose a is final: those before the first unread emission
        # (stream.run appends a's as emitted; the last pending s is not in a)
        nfinal = len(a) - 1 if end != 'halt' else len(b)
        nfinal = min(nfinal, len(a) - 1)
        for X in range(1, nfinal + 1):
            top = A[X]
            for Y in range(min(0, top - 6), top + 6):
                r = member(X, Y, X0, S0, A0, Q, nread=len(b))
                if r is None:
                    continue
                assert r == (Y < top), (qs, groups, tail, p0, X, Y, top)
                pts += 1
    return pts


if __name__ == '__main__':
    print('points checked:', check())
