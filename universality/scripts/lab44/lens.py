import random, sys
from sys_ipq import push
def trace(prog, q, periods):
    out = []
    pis = []
    for t in range(periods):
        out.append(len(q))
        for c in prog:
            if c == 0:
                q, p = push(q); pis.append(p)
            else:
                if not q: return out, 'halt', pis
                q = q[1:]
    return out, q, pis
rng = random.Random(3)
for s in sys.argv[1:]:
    prog = [0 if ch == 'P' else 1 for ch in s]
    for _ in range(4):
        q = [rng.randint(0, 1) for _ in range(rng.randint(10, 40))]
        out, qf, pis = trace(prog, q, 400)
        print(s, out[:12], out[-8:], 'pis tail', ''.join(map(str, pis[-24:])))
