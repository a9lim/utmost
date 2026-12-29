"""V37b programs with a 0 at every even phase, 0 b1 0 b2 ... 0 bK (P = 2K),
through v37b_coset.work (reversible.md section 6).  At P = 6 the two programs
of this shape with sigma 14 and 16 are the only coset hits found with writer
pairs.

    python3 v37b_zeros.py K SIGMA BMAX LMAX DEPTH JOBS
"""
import itertools
import os
import sys
from collections import Counter
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import v37b_coset as V  # noqa: E402

if __name__ == '__main__':
    K, sigma, bmax, lmax, depth, jobs = map(int, sys.argv[1:7])
    progs = []
    seen = set()
    for bs in itertools.product(range(1, bmax + 1), repeat=K):
        if sum(bs) != sigma:
            continue
        c = min(bs[i:] + bs[:i] for i in range(K))
        if c in seen:
            continue
        seen.add(c)
        progs.append([x for b in c for x in (0, b)])
    with Pool(jobs) as pool:
        res = pool.map(V.work, [(q, lmax, depth) for q in progs], chunksize=8)
    hits = [x for r in res for x in r]
    print('zeros K', K, 'P', 2 * K, 'sigma', sigma, 'register', sigma + 4 * K, 'programs', len(progs),
          'with a hit', sum(1 for r in res if r), 'cosets', dict(Counter(x[1] for x in hits)))
    for x in hits[:5]:
        print('  ', x)
