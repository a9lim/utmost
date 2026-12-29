"""Hill-climb for the largest excursion (max length minus start length)
of one program from queues of a given length.  A probe of whether draining
programs could have unbounded excursions."""
import sys, random
from sim import parse, step_period

def exc(prog, q, n, maxper):
    n0 = n; mx = n; seen = set()
    for t in range(maxper):
        if (q, n) in seen: break
        seen.add((q, n))
        r = step_period(prog, q, n)
        if r is None: break
        q, n = r
        if n > mx: mx = n
    return mx - n0

prog = parse(sys.argv[1]); n0 = int(sys.argv[2]); iters = int(sys.argv[3])
rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
maxper = 4 * n0 + 100
best_overall = -1
for restart in range(5):
    q = rng.getrandbits(n0) | (1 << (n0 - 1)); e = exc(prog, q, n0, maxper)
    for it in range(iters):
        q2 = q
        for _ in range(rng.randint(1, 3)):
            q2 ^= 1 << rng.randrange(n0)
        e2 = exc(prog, q2, n0, maxper)
        if e2 >= e:
            q, e = q2, e2
    best_overall = max(best_overall, e)
    print('restart', restart, 'excursion', e)
print('best', best_overall)
