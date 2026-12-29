"""v37b-mean2.md section 5: the background {H > 0} of a one-rate sector.

Without simulating anything, test whether {H > 0} is a staircase with steps
0 <= a_x <= q_x on columns X .. 2X, and compare with how random runs of the
sector end.  `violations` counts bad columns; a sector whose background is
sound shows at most a few (ties H = 0 on finitely many orbits), an unsound
one a positive fraction.

    python3 background.py P QMAX TRIES GENS X [seed]
"""
import math
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from invariant import invariant  # noqa: E402
from rates import programs  # noqa: E402
from m2core import run  # noqa: E402
from torus import torus  # noqa: E402
from fractions import Fraction


def kind(qs, p0, X0, S0, X):
    cycles, _ = torus(qs, p0, X0, S0)
    rates = set(Fraction(K, T) for T, K, _ in cycles)
    if len(rates) > 1:
        return 'rates differ'
    c = rates.pop()
    if c < 0:
        return 'c < 0'
    if c == 0:
        return 'c = 0'
    return 'sound' if violations(qs, p0, X0, S0, X) <= X // 50 else 'unsound'


def violations(qs, p0, X0, S0, X):
    r = invariant(qs, p0, X0, S0)
    if r is None:
        return None
    c, H, f = r
    P = len(qs)
    W = 4 * P + 8
    bad = 0
    prevU = None
    for x in range(X, 2 * X + 1):
        m = int(math.isqrt(int(2 * c * x)))
        us = range(m - W, m + W)
        ins = [H(x, u) > 0 for u in us]
        if ins[0] or not ins[-1]:
            bad += 1
            prevU = None
            continue
        k = ins.index(True)
        if not all(ins[k:]):
            bad += 1
            prevU = None
            continue
        U = us[k]
        if prevU is not None:
            ax = 1 - U + prevU
            if ax < 0 or ax > qs[(p0 + x - 1) % P]:
                bad += 1
        prevU = U
    return bad


if __name__ == '__main__':
    P, qmax, tries, ngen, X = map(int, sys.argv[1:6])
    seed = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    rng = random.Random(seed)
    tot = Counter()
    cache = {}
    for qs in programs(P, qmax):
        for _ in range(tries):
            X0 = rng.randint(1, 20)
            g = [rng.choice((0, 1, 1, 2)) for _ in range(X0)]
            tail = rng.randint(0, 2)
            p0 = rng.randrange(P)
            S0 = sum(g) + tail
            key = (tuple(qs), p0, X0, S0)
            if key not in cache:
                cache[key] = kind(qs, p0, X0, S0, X)
            out, end = run(qs, g, tail, p0, ngen, cap=50000)
            tot[(cache[key], 'lives' if end[0] in ('run', 'cap') else end[0])] += 1
    for k in sorted(tot):
        print(k, tot[k])
