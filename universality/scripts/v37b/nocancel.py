"""v37b-mean2.md section 2: in one sector, the units of Delta never cancel.

Two runs with the same (X0, S0, p0) and the same program; Delta(m) = A(m) - A'(m).
For every k the contribution of Delta(k) lands on (D(k), D(k) + Delta(k)] (or
(D(k) + Delta(k), D(k)] when negative), D the first run's.  The lemma: while
the second run has not halted, no place m gets contributions of both signs,
so sum |Delta| is carried exactly.  Checked on random programs of any mean.
"""
import random
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stream import run  # noqa: E402


def check(trials=3000, seed=11, nmax=400):
    rng = random.Random(seed)
    places = 0
    pairs = 0
    for _ in range(trials):
        P = rng.choice((1, 2, 3, 4, 6, 8))
        qs = [rng.randint(0, 5) for _ in range(P)]
        X0 = rng.randint(2, 10)
        S0 = rng.randint(0, 2 * X0)
        p0 = rng.randrange(P)

        def word():
            cuts = sorted(rng.randint(0, S0) for _ in range(X0))
            g = [b - a for a, b in zip([0] + cuts, cuts)]
            return g, S0 - cuts[-1]
        g1, t1 = word()
        g2, t2 = word()
        a1, b1, e1 = run(qs, g1, t1, p0, nmax)
        a2, b2, e2 = run(qs, g2, t2, p0, nmax)
        n = min(len(b1), len(b2))
        if n <= X0:
            continue
        pairs += 1
        A1 = A2 = 0
        D1 = [X0]
        D2 = [X0]
        Dl = []
        for k in range(n):
            A1 += a1[k]
            A2 += a2[k]
            Dl.append(A1 - A2)
            D1.append(D1[-1] + b1[k])
            D2.append(D2[-1] + b2[k])
        for k in range(n):
            assert D2[k + 1] - D1[k + 1] == Dl[k]
        # contributions
        pos, neg = set(), set()
        for k in range(n):
            d = Dl[k]
            Dk = D1[k + 1]
            if d > 0:
                pos.update(range(Dk + 1, Dk + d + 1))
            elif d < 0:
                neg.update(range(Dk + d + 1, Dk + 1))
        both = pos & neg
        assert not both, (qs, g1, t1, g2, t2, p0, sorted(both)[:5])
        # the formula itself, where the image is inside both runs
        top = min(D1[n], D2[n])
        for m in range(X0 + 1, min(top, n) + 1):
            want = sum(1 for k in range(n) if D1[k + 1] < m <= D1[k + 1] + Dl[k]) - \
                sum(1 for k in range(n) if D1[k + 1] + Dl[k] < m <= D1[k + 1])
            assert Dl[m - 1] == want, (qs, m)
            places += 1
    return pairs, places


if __name__ == '__main__':
    print('pairs, places checked:', check())
