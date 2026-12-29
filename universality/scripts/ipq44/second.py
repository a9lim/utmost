"""Over every window w (length n, phase phi), the second turnover:
the growth n'' - n' and the density of the determined window w'.
Compared with the balance density mu_b = 3 - 2^K/P."""
import sys
from sim import parse
from window import realize, turn
from maxgrow import turn as fastturn
prog = parse(sys.argv[1]); lo, hi = map(int, sys.argv[2].split('-'))
N = len(prog); P = prog.count(0)
print('mu_b = %.3f' % (3 - N / P))
for n in range(lo, hi + 1):
    best_g = -10 ** 9; best_mu = 9; arg = None
    for phi in range(N):
        pos = [i for i in range(n) if prog[(phi + i) % N] == 0]
        p = len(pos)
        for s in range(1 << p):
            q = 0
            for j, i in enumerate(pos):
                if s >> j & 1: q |= 1 << i
            q1, n1, _, w0 = fastturn(prog, q, n, phi)
            phi1 = (phi + n) % N
            if n1 == 0: continue
            q2, n2, _, w1 = fastturn(prog, q1, n1, phi1)
            g = n2 - n1
            mu = sum(w1) / len(w1) if w1 else 1
            if g > best_g: best_g, arg = g, (phi, n1, ''.join(map(str, w0)), ''.join(map(str, w1)))
            best_mu = min(best_mu, mu)
    print(n, 'max second-turnover growth', best_g, 'min density of w\' %.3f' % best_mu, 'at', arg)
