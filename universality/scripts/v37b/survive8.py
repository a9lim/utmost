"""How long do random runs last on period-8 programs of mean 2?

    python3 survive8.py NPROG QMAX SEED TRIES GENS
"""
import random
import sys
import os
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from m2core import run  # noqa: E402
from dom8 import programs  # noqa: E402

if __name__ == '__main__':
    n, qmax, seed, tries, ngen = map(int, sys.argv[1:6])
    rng = random.Random(seed + 100)
    for qs in programs(n, qmax, seed):
        c = Counter()
        best = []
        for _ in range(tries):
            X0 = rng.randint(1, 24)
            g = [rng.choice((0, 1, 1, 2)) for _ in range(X0)]
            out, end = run(qs, g, rng.randint(0, 2), rng.randrange(8), ngen, cap=20000)
            c[end[0]] += 1
            if end[0] in ('run', 'cap'):
                best.append((len(out[-1][1]), g))
            elif end[0] == 'halt':
                c['g>=%d' % (10 * (end[1] // 10))] += 0
        lens = sorted(b[0] for b in best)[-4:]
        print(' '.join(map(str, qs)), dict(c), 'longest alive', lens, flush=True)
