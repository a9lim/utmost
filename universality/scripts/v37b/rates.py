"""v37b-mean2.md section 5: does a run that lives need equal cycle rates?

For a sector (X0, S0, p0) the torus map of torus.py has cycles with mean kick
K/T.  For every mean-2 program of period P (up to rotation, entries <= QMAX),
random words; tally survivors of GENS generations by whether their sector's
cycles all have one rate.

    python3 rates.py P QMAX TRIES GENS [seed]
"""
import itertools
import os
import random
import sys
from collections import Counter
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from torus import torus  # noqa: E402
from m2core import run  # noqa: E402


def programs(P, qmax):
    seen = set()
    for qs in itertools.product(range(qmax + 1), repeat=P):
        if sum(qs) != 2 * P:
            continue
        k = min(tuple(qs[i:] + qs[:i]) for i in range(P))
        if k not in seen:
            seen.add(k)
            yield list(k)


def equal_rates(qs, p0, X0, S0):
    cycles, _ = torus(qs, p0, X0, S0)
    return len(set(Fraction(K, T) for T, K, _ in cycles)) == 1


if __name__ == '__main__':
    P, qmax, tries, ngen = map(int, sys.argv[1:5])
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    rng = random.Random(seed)
    tot = Counter()
    for qs in programs(P, qmax):
        c = Counter()
        for _ in range(tries):
            X0 = rng.randint(1, 20)
            g = [rng.choice((0, 1, 1, 2)) for _ in range(X0)]
            tail = rng.randint(0, 2)
            p0 = rng.randrange(P)
            eq = equal_rates(qs, p0, X0, sum(g) + tail)
            out, end = run(qs, g, tail, p0, ngen, cap=50000)
            c[(eq, end[0] in ('run', 'cap'))] += 1
        tot.update(c)
        if c[(False, True)] or c[(True, True)]:
            print(' '.join(map(str, qs)), 'equal&live', c[(True, True)], 'unequal&live', c[(False, True)],
                  'equal sectors', c[(True, True)] + c[(True, False)], 'of', tries, flush=True)
    print('total (equal rates, lives):', dict(tot))
