"""How random are determined windows?  Over many chains: the z-score of
|w| against Binomial(p, 1/2), the lag-1 correlation of consecutive window
densities, and the fraction of the next window changed by one flipped read."""
import sys, random, statistics
from sim import parse
from window import realize, turn
prog = parse(sys.argv[1]); n0 = int(sys.argv[2]); chains = int(sys.argv[3])
N = len(prog); rng = random.Random(5)
zs = []; pairs = []; flipfrac = []
for c in range(chains):
    phi = rng.randrange(N); n = n0
    p = sum(1 for k in range(n) if prog[(phi + k) % N] == 0)
    w = [rng.randint(0, 1) for _ in range(p)]
    q = realize(prog, phi, n, w)
    prev = None
    for i in range(8):
        # flip test on this window
        if i in (1, 3):
            from window import window as win
            cur = win(prog, phi, q, n)
            j = rng.randrange(len(cur))
            w2 = list(cur); w2[j] ^= 1
            qq = realize(prog, phi, n, w2)
            _, _, nn, a = turn(prog, phi, qq, n)
            _, _, nb, b = turn(prog, phi, q, n)
            # compare the next windows' reads up to the shorter one
            # (need the window after the turnover)
            ph1 = (phi + n) % N
            from window import window
            ra = window(prog, ph1, turn(prog, phi, qq, n)[1], nn)
            rb = window(prog, ph1, turn(prog, phi, q, n)[1], nb)
            L = min(len(ra), len(rb))
            if L: flipfrac.append(sum(ra[k] != rb[k] for k in range(L)) / L)
        phi2, q, n2, w = turn(prog, phi, q, n)
        phi, n = phi2, n2
        if n < 50: break
        p = len(w)
        if i >= 1:
            zs.append((sum(w) - p / 2) / (p / 4) ** 0.5)
            mu = sum(w) / p
            if prev is not None: pairs.append((prev, mu))
            prev = mu
print('windows', len(zs), 'z mean %.3f sd %.3f' % (statistics.mean(zs), statistics.pstdev(zs)))
if len(pairs) > 2:
    a = [x for x, _ in pairs]; b = [y for _, y in pairs]
    print('lag-1 corr of densities %.3f' % statistics.correlation(a, b))
print('one flip changes %.3f of the next window (mean of %d)' % (statistics.mean(flipfrac), len(flipfrac)))
