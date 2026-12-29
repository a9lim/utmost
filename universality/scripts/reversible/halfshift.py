"""Programs with transparent garbage for a carry pair half a period apart
(reversible.md section 3): P = 2m, E = {a, a + m}.  Also flags P + sigma a
power of two, which the (7, 3) register needs.

    python3 halfshift.py NAME PMAX KMAX LMAX DEPTH
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from eternal import survives_growing, strict_ok  # noqa: E402
from garbage import canonical, THRESH  # noqa: E402


def pow2(n):
    return n > 0 and n & (n - 1) == 0


def scan(name, pmax, kmax, lmax, depth):
    c, d = THRESH[name]
    hits = []
    for P in range(2, pmax + 1, 2):
        m = P // 2
        seen = set()
        for ks in itertools.product(range(kmax + 1), repeat=P):
            ks = list(ks)
            if 0 not in ks or c * sum(ks) <= d * P:
                continue
            cks = canonical(ks)
            if cks in seen:
                continue
            seen.add(cks)
            if any(P % q == 0 and ks == ks[q:] + ks[:q] for q in range(1, P)):
                continue
            for a in range(m):
                E = (a, a + m)
                done = False
                for L in range(1, lmax + 1):
                    for G in itertools.product((0, 1), repeat=L):
                        if survives_growing(name, ks, E, G, depth) and strict_ok(name, ks, E, G, depth):
                            hits.append((tuple(ks), E, ''.join(map(str, G)), sum(ks), pow2(P + sum(ks))))
                            done = True
                            break
                    if done:
                        break
        print(name, 'P', P, 'hits so far', len(hits), 'with P+sigma = 2^e', sum(h[-1] for h in hits), flush=True)
    return hits


if __name__ == '__main__':
    name = sys.argv[1]
    pmax, kmax, lmax, depth = map(int, sys.argv[2:6])
    hits = scan(name, pmax, kmax, lmax, depth)
    for h in hits:
        if h[-1]:
            print(h)
    print('first others:', hits[:10])
