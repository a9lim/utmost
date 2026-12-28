"""All cyclic programs of length 8 (up to rotation) on random queues:
halting fraction, mean pi, mean growth per period."""
import random, sys
from sys_ipq import push

def run(prog, q, periods, cap=4000):
    pis = []
    for t in range(periods):
        for c in prog:
            if c == 0:
                q, p = push(q)
                pis.append(p)
            else:
                if not q:
                    return 'halt', t, pis, q
                q = q[1:]
        if len(q) > cap:
            return 'big', t, pis, q
    return 'run', periods, pis, q

def canon(p):
    s = ''.join(map(str, p))
    return min(s[i:] + s[:i] for i in range(len(s)))

rng = random.Random(8)
N = 8
seen = set()
for m in range(2 ** N):
    prog = [(m >> i) & 1 for i in range(N)]
    c = canon(prog)
    if c in seen: continue
    seen.add(c)
    npush = prog.count(0)
    if npush == 0 or npush == N: continue
    res = {'halt': 0, 'big': 0, 'run': 0}
    pi0 = []; tmax = 0
    for _ in range(60):
        q = [rng.randint(0, 1) for _ in range(rng.randint(1, 12))]
        r, t, pis, qf = run(prog, q, 300)
        res[r] += 1
        if r == 'halt': tmax = max(tmax, t)
        if pis: pi0.append(1 - sum(pis) / len(pis))
    print(c.replace('0', 'P').replace('1', 'D'), res, 'frac pi=0 %.2f' % (sum(pi0) / max(1, len(pi0))), 'max halt period', tmax)
