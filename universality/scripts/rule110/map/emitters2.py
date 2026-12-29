"""emitters.py for two-object starts: every ordered pair of catalog objects
(each type and class, the second placed at every class offset the cascade
distinguishes) on every periodic A word of n increments mod 252.  Same
question: does any object list grow without bound (a restored catalyst
shedding left-movers that escape)?

python3 -I emitters2.py n [maxA]
"""
import os, sys
from collections import Counter
from itertools import product
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'supply'))
import cascade as cz

n = int(sys.argv[1]); maxA = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
vals = list(range(4, 252, 14))
words = sorted({cz.canon(w) for w in product(vals, repeat=n)})
words = [w for w in words if len(w) == n]
singles = [s[0] for s in cz.starts()]
# the second object at every offset mod 14 from its listed class: the cascade
# rejects (bad: no class) the placements that aren't ether-consistent
pairs = [[a, (b[0], b[1] + d)] for a in singles for b in singles for d in range(14)]
tally = Counter(); hits = []
for w in words:
    for st0 in pairs:
        r = cz.run(st0, list(w), maxA=maxA)
        k = r[0] if r[0] != 'bad' else 'bad:' + r[1].split()[0]
        tally[k] += 1
        if r[0] in ('grows', 'long'):
            hits.append((w, st0, r))
print('n', n, 'words', len(words), 'pairs', len(pairs), dict(tally), flush=True)
# runs that outlast maxA: rerun them long, report how they end
fin = Counter()
for w, st0, r in hits:
    r2 = cz.run(st0, list(w), maxA=300000)
    fin[(r2[0],) + ((r2[3], len(r2[4])) if r2[0] == 'cycle' else ())] += 1
print('long runs rerun to 300,000 As: (outcome, cycle length in As, objects):', dict(fin))
