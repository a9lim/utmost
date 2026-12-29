"""Arithmetic of pluggable single-A streams (no simulation).

The good-pair digraph Gamma on Z/6 (the source lane's pair table, checked
by necklace.py): a periodic gap-class word with gcd(m, 7) = 1 is plugged
iff it is a closed walk in Gamma.  For each length m: the number of
pluggable primitive necklaces, and which (K = sum k mod 6, parity
pi = m + K mod 2) they realise.  Then the class relation of each source:

  stream with m A's of class sum K per period P:  10 m + 14 K = phi(-P)
  (mod 84).  A stage of period r input periods maps (m, K) to (m', K')
  with 10 m' + 14 K' = r (10 m + 14 K)  (mod 84).

  * front-fed (any converter of the A^5 stream, eating n objects):
    10 m + 14 K = 8 n;  so pi = 0 and n = 3 m (mod 7).
  * gun-fed (gun-frame period p):  10 m + 14 K = 38 p;  so pi = p (mod 2)
    and m = p (mod 7).

python3 -I stats.py [M]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itertools import product
from collections import defaultdict
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'source'))
from srclib import G_PAIRS

M = int(sys.argv[1]) if len(sys.argv) > 1 else 7
adj = [[1 if (a, b) in G_PAIRS else 0 for b in range(6)] for a in range(6)]
print('Gamma:', {a: [b for b in range(6) if adj[a][b]] for a in range(6)})

# spectral radius by power iteration
v = [1.0] * 6
lam = 0
for _ in range(500):
    w = [sum(adj[a][b] * v[b] for b in range(6)) for a in range(6)]
    lam = max(w)
    v = [x / lam for x in w]
print('spectral radius %.6f' % lam)


def prim_necklaces(m):
    seen = set()
    for w in product(range(6), repeat=m):
        c = min(w[i:] + w[:i] for i in range(m))
        if c in seen:
            continue
        seen.add(c)
        if any(c == c[d:] + c[:d] for d in range(1, m) if m % d == 0):
            continue
        yield c


def closed(w):
    m = len(w)
    return all((w[i], w[(i + 1) % m]) in G_PAIRS for i in range(m))


def Q(w):
    return (10 * len(w) + 14 * sum(w)) % 84


for m in range(1, M + 1):
    if m % 7 == 0:
        # locked: some alignment r with (w[r+1], w[r+2]) good
        tot = good = 0
        for w in prim_necklaces(m):
            tot += 1
            if any((w[(r + 1) % m], w[(r + 2) % m]) in G_PAIRS for r in range(0, m, 7)):
                good += 1
        print('m=%d (locked): %d of %d primitive necklaces plugged at some alignment'
              % (m, good, tot))
        continue
    byK = defaultdict(list)
    n = 0
    for w in prim_necklaces(m):
        if closed(w):
            n += 1
            byK[sum(w) % 6].append(w)
    Ks = sorted(byK)
    print('m=%d: %d pluggable primitive necklaces; K mod 6 realised: %s'
          % (m, n, Ks))
    if m <= 3:
        for K in Ks:
            print('    K=%d (pi=%d, Q=%d): %s' % (K, (m + K) % 2, (10 * m + 14 * K) % 84,
                                              ' '.join(''.join(map(str, w)) for w in byK[K])))
    # front: n objects with 8 n = Q (mod 84); gun: 38 p = Q (mod 84)
    fr = defaultdict(list)
    gu = defaultdict(list)
    for K in Ks:
        q = (10 * m + 14 * K) % 84
        ns = [x for x in range(1, 200) if (8 * x) % 84 == q and 5 * x >= m]
        ps = [x for x in range(1, 200) if (38 * x) % 84 == q and x >= m]
        if ns:
            fr[min(ns)].append(K)
        if ps:
            gu[min(ps)].append(K)
    print('    front-fed: smallest n (objects eaten, 5n >= m) per K: %s' % {K: n for n, Kl in fr.items() for K in Kl})
    print('    gun-fed:   smallest p (gun periods, p >= m) per K: %s' % {K: p for p, Kl in gu.items() for K in Kl})
