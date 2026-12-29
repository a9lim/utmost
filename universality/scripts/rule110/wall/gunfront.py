"""Cook's gun with a parked glider in front of it (to its left), wall W far
behind. What happens to the gun and to the stream it lays?
Usage: python gunfront.py NAME T"""
import sys
from collections import Counter
from lib import compose, SPEC
from r110 import step
from classify import gliders
name, T = sys.argv[1], int(sys.argv[2])
res = Counter()
for j in range(SPEC[name][0]):
    for gap in (10, 24, 38, 52, 66, 80):
        row = compose([('g', name, j, 0), ('g', 'gun', 0, gap), ('wall', 13, T + 60)], lead=int(1.4 * T) + 100)
        n = len(row); x = int(row, 2); m = (1 << (n + 4)) - 1
        for t in range(T):
            x = step(x, m)
        g = gliders(x, 30, n - int(0.7 * T) - 60)
        names = [nm[0] for d, nm, w in g]
        # summarize: leftmost few, then counts
        key = (' '.join(names[:4]), dict(Counter(names)).get('A', 0) > 5)
        res[key] += 1
for k, v in res.most_common():
    print(v, 'left part:', k[0], '| A train still behind:', k[1])
