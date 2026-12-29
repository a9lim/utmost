"""Print a run: per period, length and the reads of that period."""
import sys, random
from sim import parse, step_period
prog = parse(sys.argv[1]); n0 = int(sys.argv[2]); per = int(sys.argv[3])
seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
every = int(sys.argv[5]) if len(sys.argv) > 5 else 1
rng = random.Random(seed)
q = rng.getrandbits(n0) | (1 << (n0 - 1)); n = n0
for t in range(per):
    reads = []
    r = step_period(prog, q, n, reads)
    if t % every == 0:
        print('%5d %5d %s' % (t, n, ''.join(map(str, reads))))
    if r is None:
        print('halt'); break
    q, n = r
