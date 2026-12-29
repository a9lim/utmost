"""How many period-8 programs of mean 2 have in-place domains at all?

Random programs (entries <= QMAX, true period 8), domains of 8 and 16 groups
(domsearch.classes).  Prints the counts and every program with a domain.

    python3 domsurvey8.py NPROG QMAX SEED
"""
import random
import sys
import os
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from domsearch import classes  # noqa: E402

if __name__ == '__main__':
    n, qmax, seed = map(int, sys.argv[1:4])
    rng = random.Random(seed)
    seen = set()
    hist = Counter()
    hits = []
    while len(seen) < n:
        qs = [rng.randint(0, qmax) for _ in range(8)]
        if sum(qs) != 16 or qs[:4] == qs[4:]:
            continue
        k = min(tuple(qs[i:] + qs[:i]) for i in range(8))
        if k in seen:
            continue
        seen.add(k)
        c8 = len(classes(list(k), 8))
        c16 = len(classes(list(k), 16))
        hist[(c8 > 0, c16 > 0)] += 1
        if c8 or c16:
            hits.append((k, c8, c16))
    print('programs', n, '(has B8, has B16):', dict(hist))
    for k, c8, c16 in hits:
        print('  ', ' '.join(map(str, k)), 'B8', c8, 'B16', c16, ' min entry', min(k))
