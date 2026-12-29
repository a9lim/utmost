"""Long fraction of CQ pushes over many growing programs, against the T
fraction of the parity queue (cheap-queue.md section 3).  If Psi =
#long - floor(N/2) only diffuses, CQ's fraction is 1/2 for every program."""
import random, statistics as st
from probe_s2 import types, rprog
from probe_pq import pq_types

rng = random.Random(11)
cq, pq, cqpsi = [], [], []
for _ in range(200):
    L = rng.choice([4, 8, 16, 32])
    prog = rprog(rng, L, 0.6, 1.4)
    if prog:
        toks = [rng.randint(0, 1) for _ in range(20)]
        a, _, _ = types(prog, toks, 6000)
        cq.append(sum(a[1000:]) / max(1, len(a[1000:])))
    prog = rprog(rng, L, 1.5, 3.3)
    if prog:
        toks = [rng.randint(0, 1) for _ in range(20)]
        a, _, _ = pq_types(prog, toks, 6000)
        pq.append(sum(a[1000:]) / max(1, len(a[1000:])))
for name, xs in (('CQ long', cq), ('PQ T', pq)):
    print(f'{name:8s} n={len(xs)} min {min(xs):.3f} max {max(xs):.3f} mean {st.mean(xs):.3f} sd {st.pstdev(xs):.4f}')

if __name__ == '__main__':
    rng = random.Random(12)
    out = []
    for _ in range(300):
        L = rng.choice([8, 16, 32])
        prog = rprog(rng, L, 0.6, 1.4)
        if not prog: continue
        a, _, _ = types(prog, [rng.randint(0, 1) for _ in range(20)], 8000)
        f = sum(a[2000:]) / max(1, len(a[2000:]))
        out.append((abs(f - 0.5), f, ''.join('P' if c == 0 else 'D' for c in prog)))
    out.sort(reverse=True)
    print('CQ, programs of length 8-32: |f - 1/2| > 0.02 in', sum(1 for o in out if o[0] > 0.02), 'of', len(out))
    for o in out[:12]:
        print(f'   {o[1]:.3f} {o[2]}')
