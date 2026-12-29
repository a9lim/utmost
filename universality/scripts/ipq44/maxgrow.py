"""Over every configuration of length n at phase phi (enumerated as seeds:
queues with 0 at the delete positions, a bijection onto the read words of
the window), the lengths after 1, 2, 3 turnovers.  The first turnover is
free (any seed); the question is whether later ones can grow."""
import sys
from sim import parse, T

def turn(prog, q, n, phi):
    """Run one turnover (n commands). Returns (q, n', phi', reads) or None on halt."""
    N = len(prog); reads = []
    for k in range(n):
        c = prog[(phi + k) % N]
        if c == 0:
            p = q.bit_count() & 1
            reads.append(p)
            q = T(q, n)
            q |= (1 << (n + 1)) if p == 0 else (1 << n)
            n += 2 - p
        else:
            q >>= 1; n -= 1
    return q, n, (phi + len(reads) * 0 + k + 1) % N if n is not None else None, reads

def chain(prog, q, n, phi, turns):
    out = []
    N = len(prog)
    for _ in range(turns):
        if n == 0:
            out.append(0); break
        m = n
        q, n, _, reads = turn(prog, q, n, phi)
        phi = (phi + m) % N
        out.append(n)
    return out

if __name__ == '__main__':
    prog = parse(sys.argv[1]); lo, hi = map(int, sys.argv[2].split('-'))
    N = len(prog)
    for n in range(lo, hi + 1):
        best = [-10 ** 9] * 3
        for phi in range(N):
            pos = [i for i in range(n) if prog[(phi + i) % N] == 0]
            p = len(pos)
            for s in range(1 << p):
                q = 0
                for j, i in enumerate(pos):
                    if s >> j & 1:
                        q |= 1 << i
                ch = chain(prog, q, n, phi, 3)
                for k, v in enumerate(ch):
                    best[k] = max(best[k], v - n)
        print(n, 'max growth after 1, 2, 3 turnovers:', best)
