"""S3's wall words (`4x2-seas3.md` §5): `X = (110)^k V`, `V = 111 w`. Checks a potential on `V`,
read nearest first past the wall's three cells, each cell weighted by its symbol and its position
in its run (exact to 4, then by parity): mu(V') <= mu(V) - 1 at every exempt-to-exempt bounce.

    python3 s3c_mu.py N      every w to N cells, then 100,000 random words of 10-80 cells
"""
import itertools, random, sys
from collections import Counter
from s3c_tok import step, split
K, P = 4, 2
W = {(0, 2): 1, (0, 3): 1, (0, 4): 1, (0, 5): 1, (0, 6): 1,
     (1, 1): 8, (1, 3): 2, (1, 4): 4, (1, 5): 2, (1, 6): 3}


def cls(r):
    return r if r <= K else K + 1 + ((r - K - 1) % P)


def mu(V):
    prev = None; r = 0; s = 0
    for i, x in enumerate(V):
        r = r + 1 if x == prev else 1
        prev = x
        if i >= 3:
            s += W.get((x, cls(r)), 0)
    return s


c = Counter()


def chk(X):
    k, V = split(X)
    if V == [1, 1, 1]:
        return
    x = step(X)
    if x is None:
        c['out'] += 1; return
    k2, V2 = split(x)
    if V2 == [1, 1, 1]:
        c['clean'] += 1; return
    c['falls' if mu(V2) <= mu(V) - 1 else 'FAILS'] += 1


if __name__ == '__main__':
    for n in range(int(sys.argv[1]) + 1):
        for bits in itertools.product([0, 1], repeat=n):
            V = [1, 1, 1] + list(bits)
            if V[-1] == 1 or len(V) == 3:
                chk([1, 1, 0] + V)
    random.seed(11)
    for t in range(100000):
        n = random.randint(10, 80); p = random.random()
        chk([1, 1, 0] * random.randint(1, 3) + [1, 1, 1]
            + [1 if random.random() < p else 0 for _ in range(n)] + [1])
    print(c)
