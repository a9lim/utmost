"""Clean-model search for a restored catalyst that sheds left-movers: every
single-object start (supply lane's cascade.py) on every periodic A word of
n increments mod 252; tally the outcomes and, for runs whose object list
grows, show what accumulates after many As.

python3 -I emitters.py n [maxA]
"""
import os, sys
from collections import Counter
from itertools import product
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'supply'))
import cascade as cz

n = int(sys.argv[1]); maxA = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
vals = list(range(4, 252, 14))
words = sorted({cz.canon(w) for w in product(vals, repeat=n)})
words = [w for w in words if len(w) == n]
tally = Counter(); grows = []
for w in words:
    for st0 in cz.starts():
        r = cz.run(st0, list(w), maxA=maxA)
        tally[r[0]] += 1
        if r[0] == 'grows':
            grows.append((w, st0))
print('words', len(words), dict(tally))
seen = Counter()
for w, st0 in grows:
    cas = cz.Cascade([(X, c % cz.MOD) for X, c in st0])
    p = 0
    for j in range(600):
        cas.feed(p)
        if cas.bad:
            break
        p += w[j % len(w)]
    names = tuple(sorted(Counter(X for X, P in cas.objs).items()))
    seen[(names, cas.bad.split()[0] if cas.bad else '')] += 1
for k, v in seen.most_common(12):
    print(v, k)
