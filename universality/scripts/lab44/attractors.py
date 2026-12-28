"""Where do drained runs settle? For a program, run from random queues until
the configuration at a period start repeats; report queue length, cycle
period. Also try structured long queues."""
import random, sys
from collections import Counter
from sys_ipq import push

def period_step(prog, q):
    for c in prog:
        if c == 0:
            q, _ = push(q)
        else:
            if not q:
                return None
            q = q[1:]
    return q

def settle(prog, q, maxper=20000):
    seen = {}
    for t in range(maxper):
        k = tuple(q)
        if k in seen:
            return 'cycle', len(q), t - seen[k], t
        seen[k] = t
        q = period_step(prog, q)
        if q is None:
            return 'halt', 0, 0, t
        if len(q) > 3000:
            return 'big', len(q), 0, t
    return 'open', len(q), 0, maxper

if __name__ == '__main__':
    prog = [0 if ch == 'P' else 1 for ch in sys.argv[1]]
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    from collections import Counter
    res = Counter()
    for _ in range(int(sys.argv[3]) if len(sys.argv) > 3 else 200):
        n = rng.randint(1, 200)
        q = [rng.randint(0, 1) for _ in range(n)]
        r = settle(prog, q)
        res[(r[0], r[1], r[2])] += 1
    for k, v in sorted(res.items(), key=lambda kv: -kv[1])[:30]:
        print(k, v)
