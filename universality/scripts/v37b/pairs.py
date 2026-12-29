"""Two units in one placed domain: what happens when they meet.

For a placed domain (u, p, tail), puts a unit of sign s1 at i and one of sign
s2 at j > i (i in one period, j up to 3 periods on), runs GENS generations
and classifies: 'halt', 'annihilated' (Delta empty at the end), 'one left',
'both' (two units still there), 'stack' (one place holding |Delta| = 2).

    python3 pairs.py QS U P0 TAIL NCOPIES GENS
"""
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dipoles import track  # noqa: E402


def classify(r):
    if r is None:
        return 'invalid'
    end, hist = r
    if end[0] == 'halt':
        return 'halt'
    last = hist[-1]
    if last is None:
        return 'lengths differ'
    if not last:
        return 'annihilated'
    mass = sum(abs(v) for _, v in last)
    vals = sorted(v for _, v in last)
    return 'mass %d %s' % (mass, vals[:4])


if __name__ == '__main__':
    qs = [int(c) for c in sys.argv[1].split(',')]
    u = [int(c) for c in sys.argv[2]]
    p0, tail, n, ngen = map(int, sys.argv[3:7])
    B = len(u)
    word = u * n
    base = B * (n // 6)
    for s1 in (1, -1):
        for s2 in (1, -1):
            c = Counter()
            for i in range(base, base + B):
                for j in range(i + 1, i + 3 * B):
                    c[classify(track(qs, word, tail, p0, [(i, s1), (j, s2)], ngen))] += 1
            print('%+d then %+d' % (s1, s2), dict(c))
