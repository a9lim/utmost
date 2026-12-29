"""Domains of 8 and 16 groups on random period-8 programs of mean 2 (entries <= QMAX).

    python3 dom8.py NPROG QMAX SEED B...
"""
import random
import sys
import time
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from domsearch import classes  # noqa: E402


def programs(n, qmax, seed, P=8):
    rng = random.Random(seed)
    seen = set()
    out = []
    while len(out) < n:
        qs = [rng.randint(0, qmax) for _ in range(P)]
        if sum(qs) != 2 * P or qs == [2] * P:
            continue
        k = min(tuple(qs[i:] + qs[:i]) for i in range(P))
        if k in seen:
            continue
        seen.add(k)
        out.append(list(k))
    return out


if __name__ == '__main__':
    n, qmax, seed = map(int, sys.argv[1:4])
    Bs = [int(x) for x in sys.argv[4:]]
    for qs in programs(n, qmax, seed):
        row = []
        for B in Bs:
            t = time.time()
            cl = classes(qs, B)
            row.append('B%d: %d (%.1fs)' % (B, len(cl), time.time() - t))
        print(' '.join(map(str, qs)), ' | '.join(row), flush=True)
