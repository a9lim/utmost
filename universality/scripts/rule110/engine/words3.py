"""Shortest words a scanning detector could use: has a preimage (can occur
after step 0) and is missing from the front region (first 120 cells, t in
[3000, 3400]) of at least one of 60 random seeds (the front never stops
making its words, so a word every front makes fires in every run)."""
import random
from itertools import product
import detsearch as D
def words(s, k): return set(s[i:i + k] for i in range(len(s) - k + 1))
def img(p): return ''.join(str((110 >> (int(p[i]) * 4 + int(p[i + 1]) * 2 + int(p[i + 2]))) & 1) for i in range(len(p) - 2))
rng = random.Random(7)
seeds = ['1'] + ['1' + ''.join(rng.choice('01') for _ in range(rng.randrange(0, 40))) + '1' for _ in range(59)]
K = range(4, 10)
fw = {k: [] for k in K}
for row in seeds:
    x = int(row, 2); acc = {k: set() for k in K}
    for t in range(3400):
        if t >= 3000:
            s = bin(x)[2:][:120]
            for k in K: acc[k] |= words(s, k)
        x = D.step(x)
    for k in K: fw[k].append(acc[k])
for k in K:
    pre = set(img(''.join(p)) for p in product('01', repeat=k + 2))
    common = set.intersection(*fw[k])
    avoid = sorted(w for w in pre if w not in common)
    print('k=%d: %d words can occur; every front makes %d; %d are missing from some front' % (k, len(pre), len(pre & common), len(avoid)),
          avoid[:8])
