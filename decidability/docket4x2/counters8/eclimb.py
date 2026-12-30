"""Hill-climb over E-configs (junk J, lone top at gap g above max J, A just walked down)
for the number of further C-crossings outside A (gap model)."""
import sys, random
import gcross
def score(J, g):
    J = set(J)
    if not J: return -1, ''
    j = max(J); S = J | {j + g}
    res, ev, n = gcross.run(S, j, limit=200000)
    return len(ev), ev
rng = random.Random(int(sys.argv[1])); L = int(sys.argv[2]); iters = int(sys.argv[3])
best = (-1, None)
for rep in range(int(sys.argv[4])):
    J = {0, 1} | {i for i in range(2, L) if rng.random() < 0.4}; g = rng.randint(5, 16)
    sc, ev = score(J, g)
    for it in range(iters):
        J2 = set(J); g2 = g
        for _ in range(rng.randint(1, 3)):
            if rng.random() < 0.15: g2 = max(5, g2 + rng.choice([-1, 1]))
            else: J2 ^= {rng.randrange(2, L)}
        s2, e2 = score(J2, g2)
        if s2 >= sc: J, g, sc, ev = J2, g2, s2, e2
    if sc > best[0]: best = (sc, (sorted(J), g, ev)); print(best, flush=True)
