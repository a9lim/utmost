"""Section 5: every word of up to LMAX groups (a <= AMAX, tail 0..2, every
start phase) on one mean-2 program, run GENS generations; counts by outcome,
and the growing survivors (last length >= 2 * first + 8) listed.

    python3 mean2_search.py QS LMAX AMAX GENS
"""
import itertools
import sys
import os
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mean2 import gens  # noqa: E402

if __name__ == '__main__':
    qs = [int(c) for c in sys.argv[1].split(',')]
    lmax, amax, ngen = map(int, sys.argv[2:5])
    P = len(qs)
    c = Counter()
    grow = []
    for L in range(1, lmax + 1):
        for groups in itertools.product(range(amax + 1), repeat=L):
            for tail in range(3):
                for p0 in range(P):
                    out, end = gens(qs, list(groups), tail, p0, ngen, cap=4000)
                    c[end[0]] += 1
                    if end[0] in ('run', 'cap'):
                        lens = [len(x[1]) for x in out]
                        if lens[-1] >= 2 * L + 8:
                            grow.append((groups, tail, p0, lens[::max(1, ngen // 8)]))
    print(qs, dict(c), 'growing', len(grow))
    for x in grow[:12]:
        print('  ', x)
