"""Lead 1 of the brief: reversible.md's coset scan (v37b_coset.work) on random
programs with an entry 0 or 1, at a given register size.

    python3 coset_small.py P SIGMA QMAX N LMAX DEPTH JOBS SEED
"""
import os
import random
import sys
from collections import Counter
from multiprocessing import Pool

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'reversible'))
import v37b_coset as V  # noqa: E402

if __name__ == '__main__':
    P, sigma, qmax, n, lmax, depth, jobs, seed = map(int, sys.argv[1:9])
    rng = random.Random(seed)
    progs = []
    while len(progs) < n:
        qs = [rng.randint(0, qmax) for _ in range(P)]
        if sum(qs) == sigma and min(qs) <= 1:
            progs.append(qs)
    with Pool(jobs) as pool:
        res = pool.map(V.work, [(q, lmax, depth) for q in progs], chunksize=8)
    hits = [x for r in res for x in r]
    print('P', P, 'sigma', sigma, 'programs with an entry <= 1:', n, 'with a coset hit',
          sum(1 for r in res if r), 'by coset size', dict(Counter(len(x[1]) for x in hits)), flush=True)
    for x in hits[:8]:
        print('  ', x)
