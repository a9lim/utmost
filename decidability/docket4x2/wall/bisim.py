#!/usr/bin/env python3
"""bisim.py: depth-d bisimulation classes of region words under excursions and prepending.

    bisim.py MACHINE SIDE [-n N] [-d D] [-all]

class_0(w): per entry state, the outcome kind and exit state of the excursion on w (cell 1 on).
class_d(w): class_0(w), class_{d-1} of each word an excursion leaves, class_{d-1}(0.w), class_{d-1}(1.w).
Printed: for each d, the number of classes among the words of length <= N (in the kinv language,
or all with -all). Counts that stop growing with N and d suggest a finite summary (types read from
the far end of the region toward the wall).
"""
import sys, os, itertools
from functools import lru_cache
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'steppot2'))
import ret, region

a = sys.argv[1:]; m = a.pop(0); side = a.pop(0)
N = int(a[a.index('-n') + 1]) if '-n' in a else 10
D = int(a[a.index('-d') + 1]) if '-d' in a else 8
if side == 'L': m = ret.reflect_machine(m)
T = region.parse(m); closed = ret.closed_for(m)
qin = sorted({t[2] for t in T.values() if t is not None and t[1] > 0})

@lru_cache(None)
def beh(w):
    row = []
    for q in qin:
        kind, q2, w2, t, mx = region.excursion(T, q, w, 200000, len(w) + 80, closed)
        row.append((kind, q2 if kind == 'exit' else None, w2 if kind == 'exit' else None))
    return tuple(row)

def trim(w):
    return tuple(region.trim(list(w)))

ids = {}
@lru_cache(None)
def cls(w, d):
    b = beh(w)
    if d == 0:
        key = tuple((k, q2) for k, q2, _ in b)
    else:
        key = (cls(w, 0), tuple(cls(w2, d - 1) if w2 is not None else None for _, _, w2 in b),
               cls(trim((0,) + w), d - 1), cls(trim((1,) + w), d - 1))
    return ids.setdefault((d, key), len(ids))

words = [()] + [bits for L in range(1, N + 1) for bits in itertools.product((0, 1), repeat=L) if bits[-1] == 1]
for d in range(D + 1):
    print('d=%d' % d, [len({cls(w, d) for w in words if len(w) <= k}) for k in range(N + 1)])
