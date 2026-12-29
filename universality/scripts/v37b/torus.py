"""v37b-mean2.md section 5: the torus cycles of Psi and the growth of a run.

Stream coordinates, u = x - y.  Psi(x, u) = (x + u' + S0 - 1, u'),
u' = u + Q(x) - 2x + X0 - S0 + 1.  Mod P it is a permutation of Z_P^2; on a
cycle of length T the orbit's u gains K = sum of the kicks per lap.  For a
run, list the cycles with K/T and the torus states of the top cell of every
column (the boundary) over late generations.

    python3 torus.py QS WORD P0 TAIL GENS
"""
import os
import sys
from collections import Counter
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stream import run  # noqa: E402
from region import make_Q  # noqa: E402


def torus(qs, p0, X0, S0):
    P = len(qs)
    Q = make_Q(qs, p0)

    def kick(x):
        return Q(x) - 2 * x + X0 - S0 + 1

    def step(x, u):
        u2 = u + kick(x)
        return x + u2 + S0 - 1, u2
    cyc = {}
    cycles = []
    for x0 in range(P):
        for u0 in range(P):
            if (x0, u0) in cyc:
                continue
            path, z, K = [], (x0, u0), 0
            while True:
                path.append((z[0] % P, z[1] % P))
                K += kick(z[0])
                z = step(*z)
                if (z[0] % P, z[1] % P) == path[0]:
                    break
            idx = len(cycles)
            cycles.append((len(path), K, path))
            for s in path:
                cyc[s] = idx
    return cycles, cyc


if __name__ == '__main__':
    qs = [int(c) for c in sys.argv[1].split(',')]
    groups = [int(c) for c in sys.argv[2].split(',')]
    p0, tail, ngen = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    P = len(qs)
    X0, S0 = len(groups), sum(groups) + tail
    cycles, cyc = torus(qs, p0, X0, S0)
    print('X0', X0, 'S0', S0, 'cycles (T, K, K/T):', [(T, K, str(Fraction(K, T))) for T, K, _ in cycles])
    a, b, end = run(qs, groups, tail, p0, 10 ** 6, cap=10 ** 7)
    # generations
    D = [X0]
    for x in b:
        D.append(D[-1] + x)
    G = [X0]
    while G[-1] < len(b) and D[G[-1]] < len(a):
        G.append(D[G[-1]])
        if len(G) > ngen:
            break
    A = [0]
    for x in a:
        A.append(A[-1] + x)
    lo, hi = G[len(G) // 2], G[-2]
    c = Counter()
    for x in range(lo + 1, hi + 1):
        u = x - A[x] + 1          # the top cell (x, A(x) - 1)
        c[cyc[(x % P, u % P)]] += 1
    print('generations', len(G) - 1, 'end', end, 'boundary cells by cycle (late half):',
          {i: (n, str(Fraction(cycles[i][1], cycles[i][0]))) for i, n in c.items()})
    gl = [G[i + 1] - G[i] for i in range(len(G) - 1)]
    print('generation lengths, last 12:', gl[-12:])
