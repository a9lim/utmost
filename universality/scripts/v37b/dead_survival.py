"""Section 4: does a dead entry (0) kill every run when lam is irrational?

For programs with at least one entry 0 at the given sizes, try many initial
words (random, 2 to 30 groups, a up to 2) and count the runs that read NMAX
groups without halting.  Prints per program: tries, survivors, the best
number of groups read.

    python3 dead_survival.py P SIGMA NPROG TRIES NMAX [seed]
"""
import random
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stream import run  # noqa: E402


def program(P, sigma, rng, zeros=1):
    while True:
        cuts = sorted(rng.randint(0, sigma) for _ in range(P - 1))
        qs = [b - a for a, b in zip([0] + cuts, cuts + [sigma])]
        if qs.count(0) == zeros:
            return qs


if __name__ == '__main__':
    P, sigma, nprog, tries, nmax = map(int, sys.argv[1:6])
    seed = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    zeros = int(sys.argv[7]) if len(sys.argv) > 7 else 1
    rng = random.Random(seed)
    tot = 0
    for _ in range(nprog):
        qs = program(P, sigma, rng, zeros)
        surv, best = 0, 0
        for _ in range(tries):
            X0 = rng.randint(2, 30)
            groups = [rng.choice((0, 0, 1, 1, 2)) for _ in range(X0)]
            a, b, end = run(qs, groups, rng.randint(0, 2), rng.randrange(P), nmax)
            best = max(best, len(b))
            surv += end in ('ok', 'cap')
        tot += surv > 0
        print(qs, 'tries', tries, 'survive', surv, 'best groups read', best, flush=True)
    print('programs with a survivor:', tot, 'of', nprog)
