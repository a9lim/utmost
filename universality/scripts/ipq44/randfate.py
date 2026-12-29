"""Random long queues: fate, excursion, periods to settle, final cycle length."""
import sys, random
from collections import Counter
from sim import parse, step_period

def run(prog, q, n, maxper=200000):
    seen = {}; mx = n; n0 = n
    for t in range(maxper):
        if (q, n) in seen:
            return 'cycle', mx - n0, t, n
        seen[(q, n)] = t
        r = step_period(prog, q, n)
        if r is None:
            return 'halt', mx - n0, t, 0
        q, n = r
        mx = max(mx, n)
    return 'unknown', mx - n0, maxper, n

prog = parse(sys.argv[1]); n0 = int(sys.argv[2]); trials = int(sys.argv[3])
rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
c = Counter(); exc = []; ts = []; cyc = Counter()
for _ in range(trials):
    q = rng.getrandbits(n0) | (1 << (n0 - 1))
    f, e, t, n = run(prog, q, n0)
    c[f] += 1; exc.append(e); ts.append(t)
    if f == 'cycle': cyc[n] += 1
print(dict(c), 'max exc', max(exc), 'mean periods %.1f' % (sum(ts) / len(ts)), 'max periods', max(ts))
print('cycle end lengths', sorted(cyc.items())[:20])
