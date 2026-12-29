"""Structured random probe for a cavity gun at W: k random C's (type, phase,
gap) parked left of the wall, one kick glider between them and the wall
(D1, D2 or A; W turns a D into an F, which runs into the C's). Looks for
activity next to the wall that is still going at T (window not 7-periodic).
Usage: python cavity_rand.py N T [seed]"""
import sys, random
from lib import compose, SPEC
from r110 import step
N, T = int(sys.argv[1]), int(sys.argv[2])
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 5)
WIN = 500
stats = {}
for trial in range(N):
    k = rng.randint(1, 5)
    items = []
    for i in range(k):
        c = rng.choice(['C1', 'C2', 'C3'])
        items.append(('g', c, rng.randrange(7), rng.randint(0, 40)))
    kick = rng.choice(['D1', 'D2', 'D1', 'D2', 'A'])
    items.append(('g', kick, rng.randrange(SPEC[kick][0]), rng.randint(0, 40)))
    items.append(('wall', rng.choice([13, 11, 9, 7, 3]), rng.randint(0, 40)))
    row = compose(items, lead=int(1.4 * T) + 100)
    n = len(row); x = int(row, 2); m = (1 << (n + 4)) - 1
    hist = []
    for t in range(T):
        x = step(x, m)
        if t >= T - 1500:
            hist.append(x & ((1 << WIN) - 1))
    per = next((p for p in range(1, 700) if all(hist[-1 - i] == hist[-1 - i - p] for i in range(p))), None)
    stats[per] = stats.get(per, 0) + 1
    if per != 7:
        print(trial, per, items, flush=True)
print('periods', stats)
