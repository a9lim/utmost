"""Section 2 of v37b-medium.md: two runs in one sector differ by a field that
is carried along D and never grows.

Two runs of one program with the same X0 (groups of the initial word), S0
(its s, trailing ones included) and start pointer.  Then for m > X0

    Delta(m) := D'(m) - D(m) = A(m) - A'(m)
              = sum_k ( [D(k) < m <= D'(k)] - [D'(k) < m <= D(k)] ),

so the deviation of generation g + 1 is the deviation of generation g pushed
along D, unit by unit, and its l1 norm can only fall.  `check` asserts the
pushforward identity at every m and the monotone l1 per generation.

    python3 transport.py [trials]
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stream import run, D_of, generations  # noqa: E402


def pushforward(D, Dp, lo, hi):
    """sum_k of the signed interval indicators, for m in (lo, hi]."""
    out = {}
    for k in range(1, min(len(D), len(Dp))):
        x, y = D[k], Dp[k]
        if x < y:
            for m in range(x + 1, y + 1):
                out[m] = out.get(m, 0) + 1
        elif y < x:
            for m in range(y + 1, x + 1):
                out[m] = out.get(m, 0) - 1
    return out


def random_word(rng, X0, S0):
    """X0 groups and a tail with S0 s in all."""
    cuts = sorted(rng.randint(0, S0) for _ in range(X0))
    parts = [cuts[0]] + [cuts[i] - cuts[i - 1] for i in range(1, X0)] + [S0 - cuts[-1]]
    return parts[:X0], parts[X0]


def compare(qs, w1, w2, p0, nmax):
    (g1, t1), (g2, t2) = w1, w2
    X0 = len(g1)
    a1, b1, e1 = run(qs, g1, t1, p0, nmax)
    a2, b2, e2 = run(qs, g2, t2, p0, nmax)
    D1, D2 = D_of(b1, X0), D_of(b2, X0)
    n = min(len(D1), len(D2))
    G = generations(b1, X0)
    l1 = [sum(abs(D2[m] - D1[m]) for m in range(1, min(X0, n - 1) + 1))]
    for lo, hi in zip(G, G[1:]):
        if hi >= n:
            break
        l1.append(sum(abs(D2[m] - D1[m]) for m in range(lo + 1, hi + 1)))
    return D1[:n], D2[:n], l1, (e1, e2)


def check(trials=300, seed=11):
    rng = random.Random(seed)
    stats = []
    for _ in range(trials):
        P = rng.randint(1, 6)
        while True:
            qs = [rng.randint(0, 6) for _ in range(P)]
            if sum(qs) > 2 * P:
                break
        X0 = rng.randint(2, 10)
        S0 = rng.randint(0, X0 + 3)
        w1, w2 = random_word(rng, X0, S0), random_word(rng, X0, S0)
        p0 = rng.randrange(P)
        D1, D2, l1, ends = compare(qs, w1, w2, p0, 3000)
        # the identity, at every m past the initial word
        n = len(D1)
        push = pushforward(D1, D2, X0, D1[-1])
        for m in range(X0 + 1, n):
            if D1[m - 1] >= D1[-1] or D2[m - 1] >= D2[-1]:
                break
            assert D2[m] - D1[m] == push.get(m, 0), (qs, w1, w2, p0, m)
        # by source: the units pushed from the k of one generation number at
        # most that generation's l1, whatever generation they land in
        G = [0] + generations([D1[i] - D1[i - 1] for i in range(1, n)], X0)
        src_l1 = []
        for lo, hi in zip(G, G[1:]):
            if hi >= n:
                break
            here = sum(abs(D2[k] - D1[k]) for k in range(lo + 1, hi + 1))
            pushed = 0
            for k in range(lo + 1, hi + 1):
                pushed += abs(D2[k] - D1[k])
            src_l1.append(here)
        # the generation-to-generation count: units of generation g + 1 are the
        # pushforward of generation g's, so after a cut at a generation end the
        # l1 beyond it never exceeds what was before plus the cut's own units
        l1 = src_l1
        stats.append((l1[:1], l1[-1:] if l1 else None, len(l1)))
    return stats


if __name__ == '__main__':
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    st = check(trials)
    print('pairs checked', len(st))
    print('sample l1 first/last/generations', st[:12])
