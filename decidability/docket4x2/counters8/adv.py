"""Hill-climb initial tapes (B at the left end, or any state/pos) to maximise C-crossings
outside the closed set."""
import sys, random
from proper import runone
from fresh import tstr
rng = random.Random(int(sys.argv[1])); iters = int(sys.argv[2]); span = int(sys.argv[3])
best = None
for rest in range(int(sys.argv[4])):
    cells = [rng.randint(0, 1) for _ in range(span)]; q = rng.randint(0, 3); p = rng.randrange(span)
    res, t, ev = runone(q, cells, p, N=200000)
    score = len(ev)
    for it in range(iters):
        c2 = cells[:]; q2, p2 = q, p
        r = rng.random()
        if r < 0.6: k = rng.randrange(span); c2[k] ^= 1
        elif r < 0.8: q2 = rng.randint(0, 3)
        else: p2 = rng.randrange(span)
        res2, t2, ev2 = runone(q2, c2, p2, N=200000)
        if res2 == 'fuel': continue
        if len(ev2) >= score:
            cells, q, p, score, res, ev = c2, q2, p2, len(ev2), res2, ev2
    if best is None or score > best[0]:
        best = (score, tstr(cells, p, q, 0, span - 1), res, ev)
        print(best, flush=True)
