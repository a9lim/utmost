"""Configurations as windows of future reads.

realize(prog, phi, n, w): a queue of length n at phase phi whose pushes in
the next n commands read w (cells at delete positions set to 0).
window(prog, phi, q, n): the reads of the pushes in the next n commands.
turn(prog, phi, q, n): (phi', q', n', w) after one turnover."""
from sim import parse, T


def realize(prog, phi, n, w):
    N = len(prog)
    # solve from the back: the read at command k involves q_k and cells
    # behind it, plus particles of earlier pushes, so fix cells front to
    # back by running forward and correcting q_k at each push.
    q = 0
    # forward simulation with the current guess; set q_k to fix read k.
    # Changing q_k changes only reads at commands <= k, and the earlier ones
    # through the triangular structure... so instead solve symbolically.
    C = 1 << n
    cells = [1 << i for i in range(n)]
    eqs = []
    m = n; j = 0
    for k in range(n):
        c = prog[(phi + k) % N]
        if c == 0:
            f = 0
            for x in cells:
                f ^= x
            pi = w[j]; j += 1
            eqs.append((f, pi))
            acc = 0
            for i in range(len(cells)):
                acc ^= cells[i]
                cells[i] = acc
            cells += [0, C] if pi == 0 else [C]
            m += 2 - pi
        else:
            cells.pop(0); m -= 1
    # Gaussian elimination; unknowns at delete positions set to 0
    basis = {}
    for f, pi in eqs:
        r = f ^ (pi << n)
        for piv in sorted(basis, reverse=True):
            if r >> piv & 1:
                r ^= basis[piv]
        lin = r & (C - 1)
        assert lin, 'dependent read (should not happen)'
        piv = lin.bit_length() - 1
        for k2 in list(basis):
            if basis[k2] >> piv & 1:
                basis[k2] ^= r
        basis[piv] = r
    q = 0
    for piv, r in basis.items():
        # q_piv = constant part + (free vars = 0)
        if r >> n & 1:
            q |= 1 << piv
    return q


def turn(prog, phi, q, n):
    N = len(prog); w = []
    m = n
    for k in range(m):
        c = prog[(phi + k) % N]
        if c == 0:
            p = q.bit_count() & 1
            w.append(p)
            q = T(q, n)
            q |= (1 << (n + 1)) if p == 0 else (1 << n)
            n += 2 - p
        else:
            q >>= 1; n -= 1
    return (phi + m) % N, q, n, w


def window(prog, phi, q, n):
    return turn(prog, phi, q, n)[3]


if __name__ == '__main__':
    import random
    rng = random.Random(2)
    for _ in range(200):
        Np = 2 ** rng.randint(2, 4)
        prog = [rng.randint(0, 1) for _ in range(Np)]
        phi = rng.randrange(Np); n = rng.randint(1, 30)
        p = sum(1 for k in range(n) if prog[(phi + k) % Np] == 0)
        w = [rng.randint(0, 1) for _ in range(p)]
        q = realize(prog, phi, n, w)
        assert window(prog, phi, q, n) == w
    print('realize ok')
