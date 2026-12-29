# Random search for families x^n y (or y x^n) in M4 whose class sequence over n is not eventually periodic
import sys, itertools, random
import a4
from a4 import A
a4.CAP[0] = 2000
LC = int(sys.argv[1]); N = int(sys.argv[2]); TRIES = int(sys.argv[3]); seed = int(sys.argv[4])
random.seed(seed)
def st(r): return r if isinstance(r, str) else r[0]
def main():
    C = [''.join(c) for l in range(0, LC+1) for c in itertools.product('01', repeat=l)]
    best = []
    for t in range(TRIES):
        u = ''.join(random.choice('01') for _ in range(random.randint(1, 4)))
        v = ''.join(random.choice('01') for _ in range(random.randint(0, 6))) + '1'
        pre = ''.join(random.choice('01') for _ in range(random.randint(0, 4)))
        ids = {}; seq = []
        for n in range(N):
            w = pre + u * n + v
            s = tuple(st(A(x + w)) for x in C)
            if s not in ids: ids[s] = len(ids)
            seq.append(ids[s])
        best.append((len(ids), pre, u, v, seq))
    best.sort(reverse=True)
    for b in best[:8]: print(b[0], repr(b[1]), repr(b[2]), repr(b[3]), b[4])
a4.run(main)
