import random, sys
from collections import Counter
sys.argv = sys.argv[:1]
exec(open('rounds.py').read().split("random.seed")[0])
random.seed(7)
shapes = Counter(); nruns = Counter(); halting_after = Counter()
for it in range(200000):
    n = random.randint(1, 50); dens = random.random()
    X = [1 if random.random() < dens else 0 for _ in range(n)]
    res, ev = simulate(X)
    grown = 0
    for e in ev:
        if e[0] == 'grow': grown += 1; continue
        if grown >= 1:
            d = e[1]
            nruns[(res, len(d))] += 1
            if res == 'halt':
                # abstract: residues + final
                shapes[(len(d), d[-1] if d else None)] += 1
print(sorted(nruns.items())[:60])
print(sorted(shapes.items(), key=lambda x: -x[1])[:40])
