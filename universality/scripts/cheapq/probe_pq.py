"""Calibration for probe_s2.py: the same flip probe on upstream's parity
queue (universal), same programs and seeds."""
import random, sys
from collections import deque
from probe_s2 import rprog, types as cq_types

def pq_types(prog, toks, npush, maxt=10 ** 6):
    q = deque(c for t in toks for c in ([1, 0, 1] if t == 0 else [0, 1, 0, 1]))
    z = sum(1 for c in q if c == 0) & 1
    out = []; t = 0; n = len(prog)
    while len(out) < npush and t < maxt:
        c = prog[t % n]; t += 1
        if c == 0:
            b = z; out.append(b)
            tok = [1, 0, 1] if b == 0 else [0, 1, 0, 1]
            q.extend(tok); z ^= (1 if b == 0 else 0)
        else:
            if not q: return out, 'halt', t
            x = q.popleft(); z ^= (x == 0)
    return out, len(q), t

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
for trial in range(14):
    L = rng.choice([8, 16, 32])
    prog = rprog(rng, L, 2.0, 3.2)        # PQ tokens are 3.5 cells: drift 3.5P - D
    if prog is None: continue
    toks = [rng.randint(0, 1) for _ in range(300)]
    a, ra, _ = pq_types(prog, toks, 4000)
    i = rng.randrange(len(toks)); t2 = list(toks); t2[i] ^= 1
    b, rb, _ = pq_types(prog, t2, 4000)
    m = min(len(a), len(b))
    diff = sum(x != y for x, y in zip(a[:m], b[:m]))
    p = prog.count(0); d = L - p
    print(f'  PQ D/P {d/p:.2f} flip {i:3d}: {diff}/{m} changed  ends {ra},{rb}  frac T {sum(a)/max(1,len(a)):.3f}')
