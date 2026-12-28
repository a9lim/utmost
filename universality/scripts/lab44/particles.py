"""IPQ44's system as a particle system (back coordinates). Check against sys_ipq.

Particles (m, a): m = distance from the front (decreases by 1 every command,
dies below 0), a = clock (starts at pi for a push particle, 0 for an initial
cell, +1 every push).  A push reads pi = XOR over live particles of
[m & a == 0], then creates (n_new - 1, pi), n_new = n + 2 - pi."""
import random
from sys_ipq import push


def particles_of(q):
    # initial cell at front-index i with value 1 -> particle (i, 0)
    return [(i, 0) for i, b in enumerate(q) if b]


def prun(prog, q, periods):
    parts = particles_of(q)
    n = len(q)
    pis = []
    for _ in range(periods):
        for c in prog:
            if c == 0:
                pi = 0
                for m, a in parts:
                    if m & a == 0:
                        pi ^= 1
                pis.append(pi)
                parts = [(m - 1, a + 1) for m, a in parts if m - 1 >= 0]
                n += 2 - pi
                parts.append((n - 1, pi))
            else:
                if n == 0:
                    return pis, 'halt'
                n -= 1
                parts = [(m - 1, a) for m, a in parts if m - 1 >= 0]
    return pis, n


def drun(prog, q, periods):
    pis = []
    for _ in range(periods):
        for c in prog:
            if c == 0:
                q, p = push(q)
                pis.append(p)
            else:
                if not q:
                    return pis, 'halt'
                q = q[1:]
    return pis, len(q)


if __name__ == '__main__':
    rng = random.Random(5)
    bad = 0
    for t in range(500):
        N = 2 ** rng.randint(1, 4)
        prog = [rng.randint(0, 1) for _ in range(N)]
        q = [rng.randint(0, 1) for _ in range(rng.randint(0, 12))]
        a = prun(prog, q, 30)
        b = drun(prog, q, 30)
        if a != b:
            bad += 1
            if bad < 4:
                print('MISMATCH', prog, q, a, b)
    print('mismatches', bad, 'of 500')
