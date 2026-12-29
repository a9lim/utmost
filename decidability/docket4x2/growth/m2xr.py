# max X (far-end excursion) by number of 1-runs, every word to N cells, with examples
import sys
from m2tab import G, words, R, s
N = int(sys.argv[1])
best = {}
for n in range(1, N + 1):
    for x in words(n):
        T, v, L, Lam, X = G(x)
        r = R(x)
        if r not in best or X > best[r][0]:
            best[r] = (X, [s(x)])
        elif X == best[r][0] and len(best[r][1]) < 4:
            best[r][1].append(s(x))
    G.cache_clear()
for r in sorted(best):
    print(r, best[r][0], best[r][1])
