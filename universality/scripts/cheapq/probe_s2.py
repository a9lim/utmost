"""Sigma2 dynamics: sensitivity to one initial token, drift, halting
(cheap-queue.md section 3).   python3 probe_s2.py [seed]"""
import random, sys
from collections import deque

def types(prog, toks, npush, r=0, maxt=10 ** 6):
    q = deque(toks); out = []
    t = 0; n = len(prog)
    while len(out) < npush and t < maxt:
        c = prog[t % n]; t += 1
        if c == 0:
            b = len(q) & 1; q.append(b); out.append(b)
        else:
            if not q: return out, 'halt', t
            if q[0] == 1 and r == 0: r = 1
            else: q.popleft(); r = 0
    return out, len(q), t

def rprog(rng, L, lo, hi):
    for _ in range(10000):
        prog = [rng.randint(0, 1) for _ in range(L)]
        p = prog.count(0); d = L - p
        if p and d and lo <= d / p <= hi: return prog
    return None

def main(seed=5):
    rng = random.Random(seed)
    print('flip one initial token: fraction of later push types changed')
    for trial in range(14):
        L = rng.choice([8, 16, 32])
        prog = rprog(rng, L, 1.2, 1.8)
        if prog is None: continue
        toks = [rng.randint(0, 1) for _ in range(300)]
        a, ra, ta = types(prog, toks, 4000)
        i = rng.randrange(len(toks)); t2 = list(toks); t2[i] ^= 1
        b, rb, tb = types(prog, t2, 4000)
        m = min(len(a), len(b))
        diff = sum(x != y for x, y in zip(a[:m], b[:m]))
        late = sum(x != y for x, y in zip(a[m//2:m], b[m//2:m]))
        p = prog.count(0); d = L - p
        print(f'  D/P {d/p:.2f} {"".join("P" if c==0 else "D" for c in prog):32s} flip {i:3d}: {diff}/{m} ({late} in 2nd half) ends {ra},{rb}  frac long {sum(a)/max(1,len(a)):.3f}')

if __name__ == '__main__':
    main(*(int(a) for a in sys.argv[1:]))
