"""v37b-mean2.md section 5: in one-rate sectors (c > 0), when do runs end?

The structure R = {H > 0} Δ E says every event is eventually periodic, so a
run that ends should end early.  Random words, GENS generations; histogram
of the generation at which runs halt or empty.

    python3 late.py P QMAX TRIES GENS [seed]

With P = 8 the sectors are sampled (random programs with entries <= QMAX,
random p0, X0, S0) rather than enumerated: one-rate c > 0 sectors are rare.
"""
import os
import random
import sys
from collections import Counter
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from torus import torus  # noqa: E402
from m2core import run  # noqa: E402
from rates import programs  # noqa: E402

if __name__ == '__main__':
    P, qmax, tries, ngen = map(int, sys.argv[1:5])
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    rng = random.Random(seed)
    ends = Counter()
    lives = 0
    latest = []
    sectors = []
    tried = 0
    while P == 8 and len(sectors) < 300 and tried < 200000:
        tried += 1
        qs = [rng.randint(0, qmax) for _ in range(8)]
        if sum(qs) != 16 or qs[:4] == qs[4:]:
            continue
        p0, X0, S0 = rng.randrange(8), rng.randint(1, 24), rng.randint(0, 30)
        cycles, _ = torus(qs, p0, X0, S0)
        rates = set(Fraction(K, T) for T, K, _ in cycles)
        if len(rates) == 1 and min(rates) > 0:
            sectors.append((qs, p0, X0, S0))
    for qs in (programs(P, qmax) if P != 8 else []):
        for p0 in range(P):
            for X0 in range(1, 25):
                for S0 in range(0, 30):
                    cycles, _ = torus(qs, p0, X0, S0)
                    rates = set(Fraction(K, T) for T, K, _ in cycles)
                    if len(rates) == 1 and min(rates) > 0:
                        sectors.append((qs, p0, X0, S0))
    print(len(sectors), 'one-rate c > 0 sectors')
    for _ in range(tries):
        qs, p0, X0, S0 = rng.choice(sectors)
        # a random word of X0 groups and tail with S0 s in all
        cuts = sorted(rng.randint(0, S0) for _ in range(X0))
        parts = [b - a for a, b in zip([0] + cuts, cuts + [S0])]
        g, tail = parts[:X0], parts[X0]
        if True:
            out, end = run(qs, g, tail, p0, ngen, cap=10 ** 6)
            if end[0] in ('halt', 'empty'):
                b = end[1] if end[1] < 10 else 10 * (end[1] // 10)
                ends[b] += 1
                latest.append((end[1], qs, g, tail, p0))
            else:
                lives += 1
    print('one-rate c > 0 runs: lives', lives, '; ends by generation:', sorted(ends.items()))
    latest.sort(reverse=True)
    for e in latest[:4]:
        print('  latest end', e)
