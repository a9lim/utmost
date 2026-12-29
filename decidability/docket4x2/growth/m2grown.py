# shape of the grown region: at every event, look at cells >= f0 + OFF (f0 = input's far end):
# record whether a run of 1s of length >= 2 lies there, and every gap between 1s there.
import sys, random, itertools
from collections import Counter
from m2tape import run
sys.setrecursionlimit(100000)
def shape(T, f0, OFF):
    f = T.far(); s = ''.join('1' if T.g(i) else '.' for i in range(f0 + OFF, f + 1))
    return s
if __name__ == '__main__':
    random.seed(int(sys.argv[1])); M = int(sys.argv[2]); K = int(sys.argv[3]); OFF = int(sys.argv[4])
    runs11 = Counter(); gaps = Counter(); ex = {}
    for _ in range(K):
        n = random.randint(5, M); p = random.choice([0.2, 0.35, 0.5, 0.65])
        x = tuple(1 if random.random() < p else 0 for _ in range(n)) + (1,)
        if random.random() < 0.4: x = (0,) * random.randint(1, 40) + x
        f0 = len(x) - 1
        def hook(e, q, T, d):
            s = shape(T, f0, OFF)
            core = s.strip('.')
            if '11' in core: runs11[(e, s)] += 1; ex.setdefault(('11', s), ''.join('1' if c else '.' for c in x))
            for g in core.split('1'):
                gaps[len(g)] += 1
                if len(g) >= 3: ex.setdefault(('gap', len(g), s), ''.join('1' if c else '.' for c in x))
        run(x, hook)
    print('gap lengths inside cells >= f0%+d:' % OFF, sorted(gaps.items()))
    print('11 runs there:', sum(runs11.values()))
    for k, v in sorted(ex.items())[:12]: print('  ', k, v)
