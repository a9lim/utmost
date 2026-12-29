"""M5: the largest value(D w)/value(w) and rank ratio over no-00 words of n cells."""
import sys
from m5chain import D
def val(w): return sum(b << i for i, b in enumerate(w))
def no00(n):
    def rec(p):
        if len(p) == n: yield tuple(p); return
        for x in (0, 1):
            if x == 0 and p and p[-1] == 0: continue
            if len(p) == n - 1 and x == 0: continue
            yield from rec(p + [x])
    yield from rec([])
for n in range(2, int(sys.argv[1]) + 1):
    best = (0, None); gbest = (0, None)
    for w in no00(n):
        r, u = D(w)
        if r == 'H': continue
        q = val(u) / val(w)
        if q > best[0]: best = (q, w)
        g = len(u) - len(w)
        if g > gbest[0]: gbest = (g, w)
    print(n, 'max val ratio %.3f' % best[0], ''.join(map(str, best[1])), ' max growth', gbest[0], ''.join(map(str, gbest[1])))
