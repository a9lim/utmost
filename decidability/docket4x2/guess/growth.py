import sys, random
from sim import *
spec = sys.argv[1]; T = parse(spec); m = 4; esc = escapes(T, m)
print('escapes', sorted(esc))
rng = random.Random(1)
for n in (8, 16, 32, 64, 128, 256):
    res = {'H': [], 'E': [], None: []}
    for _ in range(300):
        tape = {i: 1 for i in range(n) if rng.random() < 0.5}
        q = rng.randrange(m); pos = rng.randrange(n)
        o, t = run(T, esc, q, tape, pos, 200000)
        res[o].append(t)
    print(n, {k: (len(v), max(v) if v else 0) for k, v in res.items()})
