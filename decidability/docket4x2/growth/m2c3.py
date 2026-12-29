# C3 check on random and given words: every nest call F(u) starts at or left of the
# input's far end.  Reports max (nest start - far0) and max (leaf start - far0).
import sys, random
from m2ev import run, strip
def check(x):
    o, v, log = run(x)
    f0 = len(strip(x)) - 1
    mn = max([q + 2 - f0 for e, q in log if e == 'nest'] or [-99])
    ml = max([q - f0 for e, q in log if e in ('leaf', 'land', 'drop')] or [-99])
    return mn, ml, o
if __name__ == '__main__':
    random.seed(int(sys.argv[1])); M = int(sys.argv[2]); K = int(sys.argv[3])
    worst = -99
    for _ in range(K):
        n = random.randint(5, M)
        p = random.choice([0.2, 0.35, 0.5, 0.65])
        x = tuple(1 if random.random() < p else 0 for _ in range(n)) + (1,)
        # sometimes a long zero prefix
        if random.random() < 0.3: x = (0,) * random.randint(1, 40) + x
        mn, ml, o = check(x)
        if mn > worst:
            worst = mn; print('nest-f0', mn, 'leaf-f0', ml, o, ''.join('1' if c else '.' for c in x))
    print('done worst', worst)
