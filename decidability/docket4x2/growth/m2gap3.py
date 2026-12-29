# gaps of 3+ zeros between 1s lying wholly past f0 (the input's far end): when do they exist,
# and what happens next?  Hooks every event of m2tape.F; prints the first few words.
import sys, random, itertools
from m2tape import run
sys.setrecursionlimit(100000)
def gaps_past(T, f0):
    out = []; i = f0 + 1; f = T.far()
    last1 = None
    for j in range(f0 - 3, f + 1):
        if T.g(j):
            if last1 is not None and j - last1 - 1 >= 3 and j > f0 and j - 3 >= f0 - 2: out.append((last1, j))
            last1 = j
    return out
def scan(x):
    f0 = len(x) - 1
    ev = []
    def hook(e, q, T, d):
        gp = gaps_past(T, f0)
        if gp: ev.append((e, q - f0, gp, T.show(f0 - 4)))
    r, T = run(x, hook)
    return ev, r
if __name__ == '__main__':
    random.seed(int(sys.argv[1])); M = int(sys.argv[2]); K = int(sys.argv[3]); shown = 0
    for _ in range(K):
        n = random.randint(5, M); p = random.choice([0.2, 0.35, 0.5, 0.65])
        x = tuple(1 if random.random() < p else 0 for _ in range(n)) + (1,)
        if random.random() < 0.4: x = (0,) * random.randint(1, 40) + x
        ev, r = scan(x)
        if ev and shown < 6:
            shown += 1
            print(''.join('1' if c else '.' for c in x), r)
            for e in ev[:6]: print('   ', e)
