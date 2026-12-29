import sys, random
from sim import *
spec = sys.argv[1]; n = int(sys.argv[2]); trials = int(sys.argv[3]); T = parse(spec); esc = escapes(T, 4)
rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 0)
best = []
for _ in range(trials):
    tape = {i: 1 for i in range(n) if rng.random() < 0.5}
    q = rng.randrange(4); pos = rng.randrange(n)
    start = fmt(q, dict(tape), pos)
    o, t = run(T, esc, q, tape, pos, 10**6)
    best.append((t, o, start))
best.sort(reverse=True)
for b in best[:8]: print(b)
