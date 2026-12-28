"""Gemini's halting ray: W = (PD)^12 P D^7 on R = 1/(1+y+y^2) mod y^(3k+1)
(back-first 110110...), and the random-start behaviour of the same W."""
import random
from sys_ipq import push

def run(prog, q, periods=2000, cap=20000):
    q = list(q); lens = []
    for t in range(periods):
        lens.append(len(q))
        for c in prog:
            if c == 0:
                q, _ = push(q)
            else:
                if not q:
                    return 'halt', t, lens
                q = q[1:]
        if len(q) > cap:
            return 'big', t, lens
    return 'run', periods, lens

W = [0, 1] * 12 + [0] + [1] * 7
for k in [1, 2, 5, 10, 20, 50]:
    back = [(1, 1, 0)[i % 3] for i in range(3 * k + 1)]
    q = back[::-1]
    r, t, lens = run(W, q)
    print('k', k, 'n', len(q), r, 'at period', t, 'lens', lens[:6])
rng = random.Random(1)
from collections import Counter
c = Counter()
for _ in range(100):
    q = [rng.randint(0, 1) for _ in range(rng.randint(20, 100))]
    r, t, lens = run(W, q, 300, 3000)
    c[r] += 1
print('random starts', dict(c))
