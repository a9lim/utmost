import sys, random
from sim import *
spec = sys.argv[1]; T = parse(spec); esc = escapes(T, 4); n = int(sys.argv[2]); cap = int(sys.argv[3])
rng = random.Random(7); best = []
for trial in range(400):
    tape = {i: 1 for i in range(n) if rng.random() < 0.5}
    q = rng.randrange(4); pos = rng.randrange(n)
    start = fmt(q, tape, pos)
    r = run(T, esc, q, dict(tape), pos, cap)
    if r[0] == 'H': best.append((r[1], start))
best.sort(reverse=True)
for b in best[:4]: print(b)
