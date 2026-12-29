"""Random V37b programs at a given (P, sigma), run through v37b_coset.work.

    python3 v37b_sample.py P SIGMA QMAX N LMAX DEPTH JOBS SEED
"""
import os
import random
import sys
from collections import Counter
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import v37b_coset as V  # noqa: E402

if __name__ == '__main__':
    P, sigma, qmax, n, lmax, depth, jobs, seed = map(int, sys.argv[1:9])
    rng = random.Random(seed)
    progs = []
    while len(progs) < n:
        qs = [rng.randint(0, qmax) for _ in range(P)]
        if sum(qs) == sigma:
            progs.append(qs)
    with Pool(jobs) as pool:
        res = pool.map(V.work, [(q, lmax, depth) for q in progs])
    hits = [x for r in res for x in r]
    print('V37b P', P, 'sigma', sigma, 'random programs', n, 'with a coset hit',
          sum(1 for r in res if r), 'hits', len(hits), 'by coset size', dict(Counter(len(x[1]) for x in hits)))
    for x in hits[:6]:
        print('  ', x)
