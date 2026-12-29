"""Section 5: at mean 2, does a run stay a few periodic domains?

For random programs of mean 2 and random words (up to 40 groups), runs that
survive GENS generations are measured each generation by their *defects*:
places i where no period p <= PMAX continues (a[i] != a[i - p] for every
p, with a block of PMAX checked).  A run made of k domains has O(k) defects
whatever its length; a run with growing structure has more and more.

    python3 mean2_walls.py P NPROG TRIES GENS [seed]
"""
import random
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mean2 import gens  # noqa: E402

PMAX = 8


def defects(w):
    n = 0
    for i in range(2 * PMAX, len(w)):
        if all(any(w[j] != w[j - p] for j in range(i - PMAX + 1, i + 1)) for p in range(1, PMAX + 1)):
            n += 1
    return n


if __name__ == '__main__':
    P, nprog, tries, ngen = map(int, sys.argv[1:5])
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    rng = random.Random(seed)
    for _ in range(nprog):
        cuts = sorted(rng.randint(0, 2 * P) for _ in range(P - 1))
        qs = [b - a for a, b in zip([0] + cuts, cuts + [2 * P])]
        found = 0
        for _ in range(tries):
            X0 = rng.randint(8, 40)
            groups = [rng.choice((0, 1, 1, 1, 2)) for _ in range(X0)]
            out, end = gens(qs, groups, rng.randint(0, 2), rng.randrange(P), ngen, cap=40000)
            if end[0] not in ('run', 'cap'):
                continue
            found += 1
            ds = [defects(x[1]) for x in out[::max(1, ngen // 10)]]
            ls = [len(x[1]) for x in out[::max(1, ngen // 10)]]
            print(qs, 'len', ls, 'defects', ds, flush=True)
            if found >= 3:
                break
