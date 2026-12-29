# m2glang.py's census on random words (and the climbers' extremal words): tails from f0+OFF
import sys, random
from collections import Counter
from m2tape import Tape, Esc
from m2glang import F
sys.setrecursionlimit(100000)
random.seed(int(sys.argv[1])); M = int(sys.argv[2]); K = int(sys.argv[3]); OFF = int(sys.argv[4])
seen = Counter(); starts = Counter()
ws = []
for _ in range(K):
    n = random.randint(5, M); p = random.choice([0.2, 0.35, 0.5, 0.65])
    x = tuple(1 if random.random() < p else 0 for _ in range(n)) + (1,)
    if random.random() < 0.4: x = (0,) * random.randint(1, 40) + x
    ws.append(x)
for w in sys.argv[5:]: ws.append(tuple(1 if c == '1' else 0 for c in w))
for x in ws:
    T = Tape(x); f0 = T.far()
    try: F(T, 0, 'top', f0, OFF, seen, starts)
    except Esc: pass
print('tails:', len(seen))
for k, v in sorted(seen.items(), key=lambda t: (len(t[0]), t[0])): print('  %-20s %d' % (k, v))
print('nest starts at >= f0-1:')
for k, v in sorted(starts.items(), key=lambda t: (t[0][1], t[0][0], t[0][2])):
    if k[0] == 'nest' and k[1] >= -1: print('  ', k, v)
