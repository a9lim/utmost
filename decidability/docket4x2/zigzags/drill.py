import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from gaps import gaps
from test_pot import transitions
from lexs import S, firstdiff
from collections import Counter
cnt = Counter()
prev = None
maxrun = 0
# per trajectory: track drill positions
random.seed(4)
for t in range(20000):
    n = 14
    L = [random.randint(0, 1) for _ in range(random.randint(1, n))]
    R = [random.randint(0, 1) for _ in range(random.randint(0, n))]
    ds = []
    while True:
        a = S(L, R)
        if a is None: break
        m = cycle23(L, R)
        if m[0] != 'A': break
        b = S(m[1], m[2])
        fd = firstdiff(a, b)
        if fd is None or '|' in fd[1:]: break
        ds.append(fd[0])
        if 't0' in m[-1] and m[2] == [0, 1]: pass
        L, R = m[1], m[2]
    ups = sum(1 for x, y in zip(ds, ds[1:]) if y > x)
    cnt['ups%d' % min(ups, 5)] += 1
    if ds:
        cnt['maxrise%d' % min(max([y - x for x, y in zip(ds, ds[1:])] + [0]), 5)] += 1
print(sorted(cnt.items()))
