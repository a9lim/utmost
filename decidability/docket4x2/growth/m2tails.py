# shapes of outputs near and past the input's far end: for every word y (to N cells)
# with F(y) A- or D-type, the output cells from far(y)-K on (in y's coordinates),
# grouped by L(y).
import sys
from collections import Counter, defaultdict
from m2tab import G, words, strip
N = int(sys.argv[1]); K = int(sys.argv[2])
c = defaultdict(Counter)
for n in range(1, N+1):
    for y in words(n):
        T, v, L, Lam, X = G(y)
        if T == 'E': continue
        f0 = len(y) - 1
        # v starts at y's position - 2
        out = [v[i + 2] if 0 <= i + 2 < len(v) else 0 for i in range(f0 - K, len(v) - 2)]
        c[(T, L)][''.join('1' if b else '.' for b in out)] += 1
for k in sorted(c):
    print(k, sum(c[k].values()), sorted(c[k].items(), key=lambda t: -t[1])[:14])
